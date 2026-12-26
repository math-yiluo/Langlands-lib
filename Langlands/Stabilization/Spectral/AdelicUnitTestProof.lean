import Langlands.Stabilization.Spectral.AdelicUnitTest
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Exhaustion and simultaneous detection by tests with omitted units -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula.TwistedDiscrete.CanonicalSelectedTrace

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  (L : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))

local notation "A" => AdelicGroupPoints F G
local notation "P" => FinitePlace F

/-- A compact set is contained in an open subgroup defined by finitely many
exceptions to the specified local levels. -/
private theorem eventually_inside [LocallyOfFiniteType G.X.hom]
    (hae : ∀ x : A, ∀ᶠ p : P in cofinite, atPlace F G (.inr p) x ∈ L p)
    {C : Set A} (hc : IsCompact C) :
    ∀ᶠ V : Finset P in atTop, ∀ x ∈ C, ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p := by
  classical
  let U (V : Finset P) : Set A := {x | ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p}
  have hopen : ∀ V, IsOpen (U V) := fun V =>
    isOpen_offSubgroup F G V (fun p => (L p).toSubgroup) hae fun p => (L p).isOpen
  have hcov : C ⊆ ⋃ V, U V := by
    intro x _
    have hfin := eventually_cofinite.mp (hae x)
    refine Set.mem_iUnion.mpr ⟨hfin.toFinset, fun p hp => ?_⟩
    by_contra hn
    exact hp (hfin.mem_toFinset.mpr hn)
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover U hopen hcov
  filter_upwards [eventually_ge_atTop (s.biUnion id)] with V hV x hx p hp
  obtain ⟨T, ht, hT⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact hT p (fun h => hp (hV (Finset.mem_biUnion.mpr ⟨T, ht, h⟩)))

/-- For every identity neighborhood the compact levels outside a growing
set of places eventually lie in the neighborhood. -/
private theorem eventually_outside_subset
    (hc : IsCompact (outside (G := G) L ∅ : Set A)) {U : Set A} (ho : IsOpen U) (h1 : 1 ∈ U) :
    ∀ᶠ V : Finset P in atTop, (outside (G := G) L V : Set A) ⊆ U := by
  classical
  let B (p : P) : Set A := {x | atPlace F G (.inr p) x ≠ 1}
  have hop : ∀ p, IsOpen (B p) := fun p =>
    isOpen_ne_fun (atPlace F G (.inr p)).continuous continuous_const
  have hcov : (outside (G := G) L ∅ : Set A) \ U ⊆ ⋃ p, B p := by
    intro x hx
    by_contra hn
    have hxe : x = 1 := by
      apply ext_atPlace F G
      rintro (w | p) <;> rw [map_one]
      · change atInfinitePlace F G w x = 1
        rw [atInfinitePlace_eq_atPlace_infinite, hx.1.1, map_one]
      · exact of_not_not fun h => hn (Set.mem_iUnion.mpr ⟨p, h⟩)
    exact hx.2 (hxe.symm ▸ h1)
  obtain ⟨s, hs⟩ := (hc.diff ho).elim_finite_subcover B hop hcov
  filter_upwards [eventually_ge_atTop s] with V hV x hx
  have hx0 : x ∈ outside (G := G) L ∅ := by
    refine ⟨hx.1, by simp, fun p _ => ?_⟩
    by_cases hp : p ∈ V
    · rw [hx.2.1 p hp]
      exact (L p).one_mem
    · exact hx.2.2 p hp
  by_contra hn
  obtain ⟨p, hp, hne⟩ := Set.mem_iUnion₂.mp (hs ⟨hx0, hn⟩)
  exact hne (hx.2.1 p (hV hp))

/-- Right invariance and the support bound give a factor on the displayed
coordinates. Choose one representative of each fiber that occurs. -/
private theorem isUnitOff_of_invariant (V : Finset P) (h : A → ℂ)
    (hs : ∀ x, h x ≠ 0 → ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p)
    (hi : ∀ k ∈ outside (G := G) L V, ∀ x, h (x * k) = h x) : IsUnitOff L V h := by
  classical
  let rel (a : InfiniteAdelicGroupPoints F G) (b : ∀ p : V, PlaceGroupPoints F G (.inr p.val))
      (x : A) : Prop := infinite F G x = a ∧ (∀ p : V, atPlace F G (.inr p.val) x = b p) ∧
        ∀ p ∉ V, atPlace F G (.inr p) x ∈ L p
  refine ⟨fun a b => if e : ∃ x, rel a b x then h e.choose else 0, ?_⟩
  funext x
  by_cases hx : x ∈ {y : A | ∀ p ∉ V, atPlace F G (.inr p) y ∈ L p}
  · rw [Set.indicator_of_mem hx]
    have he : ∃ y, rel (infinite F G x) (fun p => atPlace F G (.inr p.val) x) y :=
      ⟨x, rfl, fun _ => rfl, hx⟩
    simp only [dite_eq_left he]
    obtain ⟨hy, hyV, hyL⟩ := he.choose_spec
    have hxy : x⁻¹ * he.choose ∈ outside (G := G) L V := by
      refine ⟨?_, fun p hp => ?_, fun p hp => ?_⟩
      · rw [map_mul, map_inv, hy, inv_mul_cancel]
      · rw [map_mul, map_inv, hyV ⟨p, hp⟩, inv_mul_cancel]
      · rw [map_mul, map_inv]
        exact (L p).mul_mem ((L p).inv_mem (hx p hp)) (hyL p hp)
    simpa only [mul_inv_cancel_left] using (hi _ hxy x).symm
  · rw [Set.indicator_of_notMem hx]
    exact of_not_not (fun hn => hx (hs x hn))

/-- Exhaust every test by displaying sufficiently many finite places. -/
private theorem eventually_isUnitOff [LocallyOfFiniteType G.X.hom]
    (hae : ∀ x : A, ∀ᶠ p : P in cofinite, atPlace F G (.inr p) x ∈ L p)
    (hc : IsCompact (outside (G := G) L ∅ : Set A)) {D : AdelicTwist F G} (h : D.Test) :
    ∀ᶠ V : Finset P in atTop, IsUnitOff L V h.val := by
  obtain ⟨J, hJ, hinv⟩ := h.property.1.1.2.2
  have hopen := hJ.preimage (finite F G).continuous
  have h1 : (1 : A) ∈ finite F G ⁻¹' (J : Set (FiniteAdelicGroupPoints F G)) := by
    rw [Set.mem_preimage, map_one]
    exact J.one_mem
  filter_upwards [eventually_inside L hae h.property.1.2.1.isCompact,
    eventually_outside_subset L hc hopen h1] with V hs hi
  refine isUnitOff_of_invariant L V h.val (fun x hx => hs x (subset_tsupport _ hx)) ?_
  intro k hk x
  have hke : ofFinite F G (finite F G k) = k := by
    rw [ofFinite_eq_pair, ← hk.1, pair_projections]
  simpa only [hke] using hinv (finite F G k) (hi hk) x

/-- In a finite-dimensional space the kernels of restriction to the points
already present at all later stages stabilize. -/
private theorem eventually_detect {X Y : Type*} (Q : Finset Y → X → Prop)
    (hall : ∀ x, ∀ᶠ V in atTop, Q V x)
    (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E] :
    ∀ᶠ V in atTop, ∀ f ∈ E, (∀ x, Q V x → f x = 0) → f = 0 := by
  classical
  let Z (V : Finset Y) : Submodule ℂ E := {
    carrier := {f | ∀ x, (∀ W ≥ V, Q W x) → f.val x = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun {f g} hf hg x hx => by
      change f.val x + g.val x = 0
      rw [hf x hx, hg x hx, add_zero]
    smul_mem' := fun c f hf x hx => by
      change c • f.val x = 0
      rw [hf x hx, smul_zero] }
  have hanti : Antitone Z := fun V W hVW _ hf x hx => hf x fun T hT => hx T (hVW.trans hT)
  have hex : ∃ n : ℕ, ∃ V, Module.finrank ℂ (Z V) = n := ⟨_, ∅, rfl⟩
  obtain ⟨V, hV⟩ := Nat.find_spec hex
  have heq : ∀ W ≥ V, Z W = Z V := by
    intro W hW
    exact Submodule.eq_of_le_of_finrank_le (hanti hW)
      (hV.trans_le (Nat.find_min' hex ⟨W, rfl⟩))
  filter_upwards [eventually_ge_atTop V] with W hW f hf hz
  have hmem : (⟨f, hf⟩ : E) ∈ Z W := fun x h => hz x (h W le_rfl)
  rw [heq W hW] at hmem
  funext x
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hall x)
  rw [← heq (V ∪ T) Finset.subset_union_left] at hmem
  exact hmem x (fun U hU => hT U (Finset.subset_union_right.trans hU))

/-- Tests with an omitted unit exhaust the adelic test space and simultaneously
detect any given finite-dimensional space of functions on it. -/
theorem adelicUnitTest : AdelicUnitTestStatement := by
  intro F _ _ G _ _ D L _ hae hc
  have hall := eventually_isUnitOff L hae hc (D := D)
  exact ⟨hall, fun E _ => eventually_detect (fun V (h : D.Test) => IsUnitOff L V h.val) hall E⟩

end Langlands.Stabilization.Spectral
