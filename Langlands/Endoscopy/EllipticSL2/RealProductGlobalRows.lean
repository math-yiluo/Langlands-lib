import Langlands.Endoscopy.EllipticSL2.RealProductWeakApproximation

/-! # Interpolation with the same global point at real and finite places -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Filter Langlands.Global Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
attribute [local instance high] torusTopology
attribute [local instance] torus_t2
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J X Y : Type*}
  (r : I ↪ RealPlace K) {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}

/-- A regular global sample, with the specified restriction on its finite components. -/
abbrev Row (d : K) {S : Finset (FinitePlace K)} (W : Set (Coordinates S)) :=
  {z : Torus d // z.val.val.im ≠ 0 ∧ atFinite S z ∈ W}

def realPart (u : Row d W) := atReal r u.val

def finitePart (u : Row d W) := atFinite S u.val

theorem realPart_regular (u : Row d W) : realPart r u ∈ regularLocus (radicands r d) :=
  fun i => (map_ne_zero (embedding r i)).mpr u.property.1

/-- Continuity of the finite factors in just the given finite coordinates. -/
def FiniteContinuous (E : Y → Row d W → ℂ) : Prop :=
  ∀ y u, Tendsto (E y) (comap finitePart (𝓝 (finitePart u))) (𝓝 (E y u))

theorem finiteContinuous_of_continuous (F : Y → Coordinates S → ℂ)
    (hF : ∀ y u, ContinuousAt (F y) (finitePart (d := d) (W := W) u)) :
    FiniteContinuous (d := d) (W := W) (fun y u => F y (finitePart u)) :=
  fun y u => (hF y u).tendsto.comp tendsto_comap

variable [Fintype I] [Nonempty I] [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] (hW : IsOpen W)

include hW in
theorem joint_neBot (z : Points (radicands r d)) (u : Row d W) :
    NeBot (comap (fun v : Row d W => (realPart r v, finitePart v)) (𝓝 (z, finitePart u))) := by
  apply comap_neBot
  intro U hU
  rw [nhds_prod_eq] at hU
  obtain ⟨A, hA, B, hB, h⟩ := Filter.mem_prod_iff.mp hU
  let w : FinitePoints d S := fun v => mapTorus (algebraMap K (FiniteCompletion K v.val)) d u.val
  have hw (v : S) : (w v).val.val.im ≠ 0 :=
    (map_ne_zero (algebraMap K (FiniteCompletion K v.val))).mpr u.property.1
  have hBW : B ∩ W ∈ 𝓝 (fun v => Cayley.coords (w v)) :=
    inter_mem hB (hW.mem_nhds u.property.2)
  obtain ⟨_, ⟨t, ht, ht', rfl⟩, ha⟩ :=
    (dense_globalSamples r S w hw hBW).inter_nhds_nonempty hA
  exact ⟨⟨t, ht, ht'.2⟩, h ⟨ha, ht'.1⟩⟩

variable (E : Y → Row d W → ℂ) (hE : FiniteContinuous E)
  (T : X → Tests (radicands r d))

/-- Evaluate the real tests and the finite rows at the same rational point. -/
def products (x : X × Y) (v : Row d W) : ℂ := E x.2 v * ev (T x.1) (realPart r v)

include hW hE in
theorem interpolate_at (z : Points (radicands r d)) (u : Row d W) :
    Interpolates (products r E T) (fun x => E x.2 u * ev (T x.1) z) := by
  let l := comap (fun v : Row d W => (realPart r v, finitePart v)) (𝓝 (z, finitePart u))
  have : NeBot l := joint_neBot r hW z u
  have ht : Tendsto (fun v : Row d W => (realPart r v, finitePart v)) l
      (𝓝 (z, finitePart u)) := tendsto_comap
  refine Interpolates.of_tendsto (l := l) (fun v => Finsupp.single v 1) fun x => ?_
  simp only [Finsupp.linearCombination_single, one_smul]
  exact ((hE x.2 u).mono_left ht.snd_nhds.le_comap).mul ((continuous_ev (T x.1)).tendsto z
    |>.comp ht.fst_nhds)

include hW hE in
theorem interpolate_factor (z : Points (radicands r d)) {c : Y → ℂ} (hc : Interpolates E c) :
    Interpolates (products r E T) (fun x => c x.2 * ev (T x.1) z) := by
  classical
  intro s
  obtain ⟨a, ha⟩ := hc (s.image Prod.snd)
  choose b hb using fun u => interpolate_at r hW E hE T z u s
  refine ⟨∑ u ∈ a.support, a u • b u, fun x hx => ?_⟩
  change _ = c x.2 * ev (T x.1) z
  rw [map_sum, ← ha x.2 (Finset.mem_image_of_mem Prod.snd hx)]
  conv_rhs => rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by simp only [map_smul, hb u x hx, smul_eq_mul, mul_assoc]

variable [Fintype J] (z : J → Points (radicands r d)) (hinj : Function.Injective z) (c : Y → J → ℂ)

omit [Nonempty I] [Fact (¬ IsSquare d)] in
include hinj in
theorem coefficient (h : Interpolates (products r E id)
    (fun x => distribution z (c x.2) x.1)) (j : J) : Interpolates E (fun y => c y j) := by
  classical
  let A := z '' {k | k ≠ j}
  have ha : IsClosed A := ((Set.toFinite {k | k ≠ j}).image z).isClosed
  have hn : z j ∉ A := fun ⟨k, hk, he⟩ => hk (hinj he)
  obtain ⟨g, hg, ho⟩ := product_bump (ha.isOpen_compl.mem_nhds hn)
  have hd (y : Y) : distribution z (c y) g = c y j := by
    rw [distribution, Finset.sum_eq_single j, hg, mul_one]
    · intro k _ hk
      rw [ho _ (not_not.mpr ⟨k, hk, rfl⟩), mul_zero]
    · simp
  intro s
  obtain ⟨a, ha'⟩ := h.precomp (fun y => (g, y)) s
  refine ⟨∑ v ∈ a.support, Finsupp.single v (a v * ev g (realPart r v)), fun y hy => ?_⟩
  change _ = c y j
  rw [← hd, ← show _ = distribution z (c y) g from ha' y hy, map_sum]
  conv_rhs => rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul]
  change _ = a v * (E y v * ev g (realPart r v))
  ring

include hW hE hinj in
theorem interpolation_iff :
    Interpolates (products r E id) (fun x => distribution z (c x.2) x.1) ↔
      ∀ j, Interpolates E (fun y => c y j) := by
  refine ⟨coefficient r E z hinj c, fun h => ?_⟩
  exact Interpolates.sum (b := fun j (x : Tests (radicands r d) × Y) => c x.2 j * ev x.1 (z j))
    fun j => interpolate_factor r hW E hE id (z j) (h j)

include hW hE hinj in
/-- Include both the source rows and the torus tests in the interpolation. -/
theorem paired_products_iff (R : X → Row d W → ℂ)
    (hT : ∀ f u, R f u = ev (T f) (realPart r u)) (B : Y → X → ℂ) :
    Interpolates (fun x : (X ⊕ Tests (radicands r d)) × Y => fun u =>
      E x.2 u * Sum.elim (fun f => R f u) (fun g => ev g (realPart r u)) x.1)
      (fun x => Sum.elim (B x.2) (distribution z (c x.2)) x.1) ↔
      (∀ y f, B y f = distribution z (c y) (T f)) ∧
        ∀ j, Interpolates E (fun y => c y j) := by
  constructor
  · intro h
    refine ⟨fun y f => h.eq (x := (.inl f, y)) (y := (.inr (T f), y)) ?_,
      (interpolation_iff r hW E hE z hinj c).mp ?_⟩
    · exact funext fun u => congrArg (E y u * ·) (hT f u)
    · exact h.precomp (fun x : Tests (radicands r d) × Y => (.inr x.1, x.2))
  · rintro ⟨hb, hc⟩
    have h := ((interpolation_iff r hW E hE z hinj c).mpr hc).precomp
      (fun x : (X ⊕ Tests (radicands r d)) × Y => (Sum.elim T id x.1, x.2))
    convert h using 1
    · funext x u
      rcases x with ⟨f | g, y⟩
      · exact congrArg (E y u * ·) (hT f u)
      · rfl
    · funext x
      rcases x with ⟨f | g, y⟩
      · exact hb y f
      · rfl

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
