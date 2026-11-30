import Langlands.Cohomology.ModuleComplex.CochainInvolutionSummand
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Cohomology of a cochain involution summand -/

noncomputable section

universe u

open CategoryTheory HomologicalComplex Langlands.Algebra

namespace Langlands.Cohomology.ModuleComplex

variable {R : Type u} [CommRing R]
  {K L : CochainComplex (ModuleCat.{u} R) ℕ}

/-- The cohomology map commutes with scalar multiplication of cochain maps. -/
theorem homologyMap_smul_eq (r : R) (a : K ⟶ L) (n : ℕ) :
    homologyMap (r • a) n = r • homologyMap a n := by
  have h : cyclesMap (r • a) n = r • cyclesMap a n := by
    apply (cancel_mono (L.iCycles n)).mp
    rw [cyclesMap_i, Linear.smul_comp, cyclesMap_i, HomologicalComplex.smul_f_apply,
      Linear.comp_smul]
  apply (cancel_epi (K.homologyπ n)).mp
  rw [homologyπ_naturality, h, Linear.smul_comp, Linear.comp_smul, ← homologyπ_naturality]

variable (i : L ⟶ K) (p : K ⟶ L) (hip : i ≫ p = 𝟙 L) (n : ℕ)

include hip in
/-- The cohomology inclusion of a cochain retract is injective. -/
theorem injective_homologyMap_of_retract : Function.Injective (homologyMap i n).hom := by
  have h : homologyMap i n ≫ homologyMap p n = 𝟙 _ := by
    rw [← homologyMap_comp, hip, homologyMap_id]
  exact Function.LeftInverse.injective fun x => ConcreteCategory.congr_hom h x

include hip in
/-- The image of cohomology of a cochain retract is the fixed submodule of
the induced projection on the ambient cohomology. -/
theorem mem_range_homologyMap_retract (x : K.homology n) :
    x ∈ (homologyMap i n).hom.range ↔ (homologyMap (p ≫ i) n).hom x = x := by
  rw [homologyMap_comp]
  constructor
  · rintro ⟨y, rfl⟩
    have h : homologyMap i n ≫ homologyMap p n = 𝟙 _ := by
      rw [← homologyMap_comp, hip, homologyMap_id]
    change (homologyMap i n).hom ((homologyMap p n).hom ((homologyMap i n).hom y)) =
      (homologyMap i n).hom y
    exact congrArg (homologyMap i n).hom (ConcreteCategory.congr_hom h y)
  · intro h
    exact ⟨(homologyMap p n).hom x, h⟩

variable (σ : K ⟶ K) (hσ : σ ≫ σ = 𝟙 K) (s c : R)
  (hs : s * s = 1) (hc : c + c = 1)

private abbrev partIncl := involutionCochainInclusion σ s
private abbrev partProj := involutionCochainProjection σ s hσ c hs

include hσ in
/-- A cochain involution induces an involution on each cohomology module. -/
lemma homologyInvolution_involutive (n : ℕ) :
    Function.Involutive (homologyMap σ n).hom := by
  intro x
  have h : homologyMap σ n ≫ homologyMap σ n = 𝟙 _ := by
    rw [← homologyMap_comp, hσ, homologyMap_id]
  exact ConcreteCategory.congr_hom h x

include hσ hs hc in
private theorem homologyMap_involutionInclusion_range (n : ℕ) :
    (homologyMap (partIncl σ s) n).hom.range = involutionPart (homologyMap σ n).hom s := by
  let i := partIncl σ s
  let p := partProj σ hσ s c hs
  let S := (homologyMap σ n).hom
  let q := involutionProjector S (homologyInvolution_involutive σ hσ n) s c hs
  have hip : i ≫ p = 𝟙 _ := involutionCochainInclusion_projection σ s hσ c hs hc
  have hpi : (homologyMap (p ≫ i) n).hom = (involutionPart S s).subtype.comp q := by
    have h := involutionCochainProjection_inclusion σ s hσ c hs
    rw [show p ≫ i = c • (𝟙 K + s • σ) from h, homologyMap_smul_eq, homologyMap_add,
      homologyMap_smul_eq, homologyMap_id]
    rfl
  ext x
  rw [mem_range_homologyMap_retract i p hip, hpi]
  change (q x).val = x ↔ _
  constructor
  · intro h
    exact h ▸ (q x).property
  · intro h
    let y : involutionPart S s := ⟨x, h⟩
    exact congrArg Subtype.val (LinearMap.congr_fun
      (involutionProjector_subtype S (homologyInvolution_involutive σ hσ n) s c hs hc) y)

/-- Taking cohomology commutes with the specified eigensummand of a
cochain involution when `s² = 1` and `2c = 1`. -/
def involutionCochainHomologyEquiv (n : ℕ) :
    (involutionCochain σ s).homology n ≃ₗ[R] involutionPart (homologyMap σ n).hom s :=
  (LinearEquiv.ofInjective (homologyMap (partIncl σ s) n).hom
    (injective_homologyMap_of_retract (partIncl σ s) (partProj σ hσ s c hs)
      (involutionCochainInclusion_projection σ s hσ c hs hc) n)).trans
      (LinearEquiv.ofEq _ _ (homologyMap_involutionInclusion_range σ hσ s c hs hc n))

lemma involutionCochainHomologyEquiv_val (n : ℕ) (x : (involutionCochain σ s).homology n) :
    (involutionCochainHomologyEquiv σ hσ s c hs hc n x).val =
      (homologyMap (partIncl σ s) n).hom x := rfl

end Langlands.Cohomology.ModuleComplex
