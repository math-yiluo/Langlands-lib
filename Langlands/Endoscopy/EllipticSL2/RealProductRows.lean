import Langlands.Endoscopy.EllipticSL2.RealConeInterpolation
import Langlands.Endoscopy.TransferFactor.ArchCentralProductInterpolation

/-! # Joint sampling on finite products of real norm-one tori -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Filter Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
attribute [local instance high] torusTopology
attribute [local instance] torus_compact torus_t2
set_option autoImplicit false

/-- A torus test taking value one at a prescribed point and vanishing off its neighbourhood. -/
theorem bump {d : ℝ} [Fact (¬ IsSquare d)] {z : Torus d} {U : Set (Torus d)}
    (hU : U ∈ 𝓝 z) : ∃ g : torusTests d, g.val z = 1 ∧ ∀ y, y ∉ U → g.val y = 0 := by
  let e := fun x : Torus d => (x.val.val.re, x.val.val.im)
  have hi : Function.Injective e := fun x y h => Subtype.ext (Units.ext (QuadraticAlgebra.ext
    (congrArg Prod.fst h) (congrArg Prod.snd h)))
  have he : Topology.IsEmbedding e := ((coords_continuous d).isClosedEmbedding hi).isEmbedding
  rw [he.isInducing.nhds_eq_comap] at hU
  obtain ⟨V, hV, h⟩ := mem_comap.mp hU
  obtain ⟨φ, hs, _, hd, _, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) hV
  let g : torusTests d := ⟨fun y => (φ (e y) : ℂ), HasCompactSupport.of_compactSpace _,
    fun p => (φ p : ℂ), Complex.ofRealCLM.contDiff.comp hd, rfl⟩
  refine ⟨g, ?_, fun y hy => ?_⟩
  · change (φ (e z) : ℂ) = 1
    rw [h1, Complex.ofReal_one]
  · have hn : e y ∉ tsupport φ := fun hm => hy (h (hs hm))
    change (φ (e y) : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, Complex.ofReal_zero]

variable {I : Type*} [Fintype I] {d : I → ℝ}

abbrev Points (d : I → ℝ) := ∀ i, Torus (d i)
abbrev Tests (d : I → ℝ) := ∀ i, torusTests (d i)

/-- Value of a pure tensor of tests at one tuple. -/
def ev (g : Tests d) (y : Points d) : ℂ := ∏ i, (g i).val (y i)

theorem continuous_ev (g : Tests d) : Continuous (ev g) := by
  unfold ev
  exact continuous_finsetProd _ fun i _ =>
    (test_continuous (coords_continuous (d i)) (g i)).comp (continuous_apply i)

variable [∀ i, Fact (¬ IsSquare (d i))]

theorem product_bump {x : Points d} {U : Set (Points d)} (hU : U ∈ 𝓝 x) :
    ∃ g : Tests d, ev g x = 1 ∧ ∀ y, y ∉ U → ev g y = 0 := by
  rw [nhds_pi] at hU
  obtain ⟨K, _, V, hV, h⟩ := Filter.mem_pi.mp hU
  choose g hg hg' using fun i => bump (hV i)
  refine ⟨g, by simp [ev, hg], fun y hy => ?_⟩
  have hn : ¬ ∀ i, y i ∈ V i := fun hp => hy (h fun i _ => hp i)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hg' i (y i) hi)

variable {J : Type*} [Fintype J] (S : Set (Points d)) (z : J → Points d) (c : J → ℂ)

/-- Evaluation on a set of tuples that need not be a Cartesian product. -/
def samples (S : Set (Points d)) (g : Tests d) (r : S) : ℂ := ev g r.val

def distribution (g : Tests d) : ℂ := ∑ j, c j * ev g (z j)

omit [∀ i, Fact (¬ IsSquare (d i))] in
theorem interpolate_eval {x : Points d} (hx : x ∈ closure S) :
    Interpolates (samples S) (fun g => ev g x) := by
  have := mem_closure_iff_comap_neBot.mp hx
  have ht : Tendsto (fun r : S => r.val) (comap Subtype.val (𝓝 x)) (𝓝 x) := tendsto_comap
  refine Interpolates.of_tendsto (l := comap Subtype.val (𝓝 x)) (fun r : S => Finsupp.single r 1)
    (fun g => ?_)
  simp only [Finsupp.linearCombination_single, one_smul]
  exact ((continuous_ev g).tendsto x).comp ht

/-- Distinct tuples with nonzero weight must be approachable jointly. -/
theorem evaluation_iff (hz : Function.Injective z) :
    Interpolates (samples S) (distribution z c) ↔ ∀ j, c j ≠ 0 → z j ∈ closure S := by
  classical
  constructor
  · intro h j hj
    by_contra hn
    let F := z '' {k | k ≠ j}
    have hf : IsClosed F := ((Set.toFinite {k | k ≠ j}).image z).isClosed
    have ho : z j ∉ F := fun ⟨k, hk, he⟩ => hk (hz he)
    have hu : (closure S ∪ F)ᶜ ∈ 𝓝 (z j) :=
      (isClosed_closure.union hf).isOpen_compl.mem_nhds (not_or.mpr ⟨hn, ho⟩)
    obtain ⟨g, h1, h0⟩ := product_bump hu
    have hzero : samples S g = 0 := funext fun r => h0 _ fun ha => ha (.inl (subset_closure r.property))
    obtain ⟨b, hb⟩ := h {g}
    have he := hb g (by simp)
    rw [hzero, Finsupp.linearCombination_zero_apply, distribution, Finset.sum_eq_single j,
      h1, mul_one] at he
    · exact hj he.symm
    · intro k _ hk
      rw [h0 _ (fun ha => ha (.inr ⟨k, hk, rfl⟩)), mul_zero]
    · simp
  · intro h
    apply Interpolates.sum (b := fun j g => c j * ev g (z j))
    intro j
    by_cases hj : c j = 0
    · exact fun s => ⟨0, fun g _ => by simp [hj]⟩
    exact (interpolate_eval S (h j hj)).const_mul (c j)

variable {X : Type*} (R : X → S → ℂ) (D : X → ℂ) (T : X → Tests d)

/-- Source rows and target evaluation are sampled on the same set of tuples. -/
def pairedRows : X ⊕ Tests d → S → ℂ := Sum.elim R (samples S)

theorem paired_iff (hz : Function.Injective z) (hT : ∀ f, R f = samples S (T f)) :
    Interpolates (pairedRows S R) (Sum.elim D (distribution z c)) ↔
      (∀ f, D f = distribution z c (T f)) ∧ (∀ j, c j ≠ 0 → z j ∈ closure S) := by
  constructor
  · intro h
    refine ⟨fun f => h.eq (x := .inl f) (y := .inr (T f)) (hT f), ?_⟩
    exact (evaluation_iff S z c hz).mp (h.precomp Sum.inr)
  · rintro ⟨hD, hc⟩
    have h := ((evaluation_iff S z c hz).mpr hc).precomp (Sum.elim T id)
    have he : samples S ∘ Sum.elim T id = pairedRows S R := by
      funext x
      cases x with
      | inl f => exact (hT f).symm
      | inr g => rfl
    have hd : distribution z c ∘ Sum.elim T id = Sum.elim D (distribution z c) := by
      funext x
      cases x with
      | inl f => exact (hD f).symm
      | inr g => rfl
    rwa [he, hd] at h

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
