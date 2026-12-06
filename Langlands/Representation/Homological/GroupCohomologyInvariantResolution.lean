import Langlands.Representation.Homological.GroupCohomologyDimensionShift

/-! # The natural group cohomology comparison for an acyclic resolution -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands

open CategoryTheory CategoryTheory.Limits groupCohomology

variable {k G : Type} [CommRing k] [Group G]

/-- An acyclic resolution described by the short exact sequences of its successive
cycles. Its initial representation is `cycles 0`. -/
structure GroupCohomologyInvariantResolution (k G : Type) [CommRing k] [Group G] where
  cycles : ℕ → Rep k G
  terms : ℕ → Rep k G
  inclusion : ∀ i, cycles i ⟶ terms i
  differential : ∀ i, terms i ⟶ cycles (i + 1)
  zero : ∀ i, inclusion i ≫ differential i = 0
  shortExact : ∀ i, (ShortComplex.mk (inclusion i) (differential i) (zero i)).ShortExact
  acyclic : ∀ i q, IsZero (groupCohomology (terms i) (q + 1))

namespace GroupCohomologyInvariantResolution

variable (R : GroupCohomologyInvariantResolution k G)

/-- The short exact sequence linking successive cycle representations. -/
abbrev shortComplex (i : ℕ) : ShortComplex (Rep k G) :=
  ShortComplex.mk (R.inclusion i) (R.differential i) (R.zero i)

local notation "Inv" => Rep.invariantsFunctor k G

/-- The composite of the inverse invariant identification in degree zero with the
connecting homomorphisms from degree zero through degree `q`. -/
def invariantsToGroupCohomology : (q i j : ℕ) → i + q = j →
    ((Inv).obj (R.cycles j) ⟶ groupCohomology (R.cycles i) q)
  | 0, i, j, h => by
    subst j
    exact (H0Iso (R.cycles i)).inv
  | q + 1, i, j, h =>
    invariantsToGroupCohomology q (i + 1) j (by omega) ≫
      δ (R.shortExact i) q (q + 1) rfl

/-- All the connecting homomorphisms used in the comparison are epimorphisms. -/
theorem epi_invariantsToGroupCohomology (q i j : ℕ) (h : i + q = j) :
    Epi (R.invariantsToGroupCohomology q i j h) := by
  induction q generalizing i with
  | zero =>
    subst j
    change Epi (H0Iso (R.cycles i)).inv
    infer_instance
  | succ q ih =>
    let := ih (i + 1) (by omega)
    let := epi_δ_of_isZero (R.shortExact i) q (R.acyclic i q)
    rw [invariantsToGroupCohomology]
    infer_instance

/-- Compatible maps of the short exact sequences commute with the comparison
from invariants to group cohomology. -/
theorem invariantsToGroupCohomology_natural {S : GroupCohomologyInvariantResolution k G}
    (F : ∀ i, R.shortComplex i ⟶ S.shortComplex i)
    (hF : ∀ i, (F i).τ₃ = (F (i + 1)).τ₁) (q i j : ℕ) (h : i + q = j) :
    R.invariantsToGroupCohomology q i j h ≫ groupCohomology.map (.id G) (F i).τ₁ q =
      (Inv).map (F j).τ₁ ≫ S.invariantsToGroupCohomology q i j h := by
  induction q generalizing i with
  | zero =>
    subst j
    apply (cancel_mono (H0Iso (S.cycles i)).hom).mp
    simp [invariantsToGroupCohomology, Category.assoc]
  | succ q ih =>
    simp only [invariantsToGroupCohomology, Category.assoc]
    rw [δ_naturality (R.shortExact i) (S.shortExact i) (F i), hF i, ← Category.assoc,
      ih (i + 1), Category.assoc]

/-- The comparison has kernel the image of the differential on the preceding
invariant cochains. -/
theorem ker_invariantsToGroupCohomology (q i j : ℕ) (h : i + q = j) :
    LinearMap.ker (R.invariantsToGroupCohomology (q + 1) i (j + 1) (by omega)).hom =
      LinearMap.range ((Inv).map (R.differential j)).hom := by
  induction q generalizing i with
  | zero =>
    subst j
    let X := R.shortComplex i
    let D := δ (R.shortExact i) 0 1 rfl
    let g := groupCohomology.map (.id G) X.g 0
    let g₀ := (Inv).map X.g
    have hExact : LinearMap.range g.hom = LinearMap.ker D.hom :=
      (mapShortComplex₃_exact (R.shortExact i) (rfl : 0 + 1 = 1)).moduleCat_range_eq_ker
    have hNat (y : groupCohomology X.X₂ 0) : (H0Iso X.X₃).hom (g y) = g₀ ((H0Iso X.X₂).hom y) :=
      congrArg (fun a : groupCohomology X.X₂ 0 ⟶ (Inv).obj X.X₃ => a y)
        (map_id_comp_H0Iso_hom X.g)
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    simp only [invariantsToGroupCohomology, Nat.add_zero]
    change D ((H0Iso X.X₃).inv x) = 0 ↔ ∃ y, g₀ y = x
    constructor
    · intro hx
      have hmem : (H0Iso X.X₃).inv x ∈ LinearMap.range g.hom := by
        rwa [hExact, LinearMap.mem_ker]
      obtain ⟨y, hy⟩ := hmem
      refine ⟨(H0Iso X.X₂).hom y, ?_⟩
      rw [← hNat, show g y = (H0Iso X.X₃).inv x from hy]
      simp
    · rintro ⟨y, rfl⟩
      have hmem : g ((H0Iso X.X₂).inv y) ∈ LinearMap.ker D.hom := by
        rw [← hExact]
        exact ⟨(H0Iso X.X₂).inv y, rfl⟩
      have hy : (H0Iso X.X₃).hom (g ((H0Iso X.X₂).inv y)) = g₀ y := by
        rw [hNat]
        simp
      simpa only [← hy, Iso.hom_inv_id_apply] using (LinearMap.mem_ker.mp hmem)
  | succ q ih =>
    let D := δ (R.shortExact i) (q + 1) (q + 1 + 1) rfl
    have hD : Mono D := mono_δ_of_isZero (R.shortExact i) (q + 1) (R.acyclic i q)
    have hinj : Function.Injective D := (ModuleCat.mono_iff_injective D).mp hD
    rw [← ih (i + 1) (by omega), invariantsToGroupCohomology]
    ext x
    simp only [LinearMap.mem_ker, ModuleCat.hom_comp, LinearMap.comp_apply]
    exact ⟨fun hx => hinj (hx.trans (map_zero D.hom).symm), fun hx => by rw [hx, map_zero]⟩

end GroupCohomologyInvariantResolution

end Langlands
