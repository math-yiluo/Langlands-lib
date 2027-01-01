import Langlands.Endoscopy.Cover.Levi.StabilizerArtin
import Langlands.Endoscopy.Cover.FiniteWeilMap
import Langlands.Endoscopy.TorusLLC.EmbeddedExtension
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Ordinary torus correspondence in finite splitting coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TorusLLC
open scoped Classical _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace SplittingCorrespondence

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
  [FiniteDimensional F K] [IsGalois F K]
  [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
  {W : Type} [Group W] [TopologicalSpace W] (ρ : W →ₜ* Gal(AlgebraicClosure F/F))

local notation "Ω" => AlgebraicClosure F

/-- Restrict the given projection to the chosen splitting field. -/
def projection : W →ₜ* Gal(K/F) :=
  ⟨finiteWeilMap F K Ω ρ.toMonoidHom,
    continuous_finiteWeilMap F K Ω (q := ρ.toMonoidHom) ρ.continuous⟩

/-- For the image of a Weil subgroup in `Gal(K/F)`, take the fixed field
and use reciprocity for its embedding into the algebraic closure. -/
def artin (r : Reciprocity ρ) (A : Subgroup W) (v : W) : Kˣ :=
  let E := IntermediateField.fixedField (A.map (projection K ρ).toMonoidHom)
  let j := (IsScalarTower.toAlgHom F K Ω).comp E.val
  if h : v ∈ weilSubgroup ρ j.fieldRange then
    Units.map E.val.toMonoidHom (extensionReciprocity j r ⟨v, h⟩)
  else 1

variable (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)

local notation "ι" => cocharacterLattice.towerExtension F K Ω T
local notation "e" => AddEquiv.ofBijective ι (cocharacterLattice.towerExtension_bijective F K Ω T hs)
local notation "κ" => torusAction F K T
local notation "γ" => torusAction F Ω T

/-- Extend a dual point by precomposition with inverse extension of cocharacters. -/
def liftDual : AnalyticDual κ →ₜ* AnalyticDual γ where
  toFun a := (AnalyticDual.character γ).symm
    ((AnalyticDual.character κ a).comp (e).symm.toAddMonoidHom.toMultiplicative)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    apply (continuous_induced_rng (f := AnalyticDual.coordinates γ)).mpr
    exact continuous_pi fun ν => (continuous_apply ((e).symm ν)).comp
      (show Continuous (AnalyticDual.coordinates κ) from continuous_induced_dom)

omit [FiniteDimensional F K] [IsGalois F K] in
theorem liftDual_eval (a : AnalyticDual κ)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :
    AnalyticDual.coordinates γ (liftDual K T hs a) (ι ν) = AnalyticDual.coordinates κ a ν := by
  change AnalyticDual.coordinates κ a ((e).symm ((e) ν)) = _
  rw [AddEquiv.symm_apply_apply]

theorem liftDual_smul (w : W) (a : AnalyticDual κ) :
    liftDual K T hs (projection K ρ w • a) = ρ w • liftDual K T hs a := by
  apply (AnalyticDual.character γ).injective
  apply MonoidHom.ext
  intro m
  obtain ⟨ν, hν⟩ := (cocharacterLattice.towerExtension_bijective F K Ω T hs).2 m.toAdd
  change AnalyticDual.coordinates γ (liftDual K T hs (projection K ρ w • a)) m.toAdd =
    AnalyticDual.coordinates γ (liftDual K T hs a) (γ (ρ w)⁻¹ m.toAdd)
  have he := cocharacterLattice.towerExtension_galois F K Ω T hs (projection K ρ w⁻¹) (ρ w⁻¹)
    (fun x => (AlgEquiv.restrictNormal_commutes (ρ w⁻¹) K x).symm) ν
  rw [map_inv (projection K ρ), map_inv ρ] at he
  change ι (κ (projection K ρ w)⁻¹ ν) = γ (ρ w)⁻¹ (ι ν) at he
  rw [← hν, liftDual_eval, ← he, liftDual_eval]
  rfl

/-- View a finite-coordinate cocycle as a cocycle in the absolute coordinates. -/
def liftCocycle : ordinaryCocycles κ (projection K ρ) →* ordinaryCocycles γ ρ where
  toFun z := ⟨⟨fun w => liftDual K T hs (z.val w), (liftDual K T hs).continuous.comp z.val.continuous⟩,
    fun w v => by
      change liftDual K T hs (z.val (w * v)) = _
      rw [z.property, map_mul, liftDual_smul]
      rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Pull the absolute correspondence back to the chosen splitting field. -/
def ofAbsolute [TopologicalSpace F] (A : Correspondence ρ) :
    SplittingCorrespondence (projection K ρ) := fun T hT hs =>
  (A T hT).comp (liftCocycle K ρ T hs)

end SplittingCorrespondence

open SplittingCorrespondence

/-- Transport of the ordinary correspondence to `K`, before dividing out coboundaries. -/
def SplittingCoordinatesStatement : Prop :=
  ∀ {F : Type} [Field F] [TopologicalSpace F] (K : Type) [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    {W : Type} [Group W] [TopologicalSpace W] (ρ : W →ₜ* Gal(AlgebraicClosure F/F))
    (A : Correspondence ρ), IsNaturalCorrespondence ρ A →
    IsSplittingCorrespondence (projection K ρ) (ofAbsolute K ρ A) ∧
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp),
      Function.Bijective (liftCocycle K ρ T hs) ∧
      ∀ z w ν, AnalyticDual.coordinates _ ((liftCocycle K ρ T hs z).val w)
        (cocharacterLattice.towerExtension F K (AlgebraicClosure F) T ν) =
          AnalyticDual.coordinates _ (z.val w) ν

end Langlands.Endoscopy.Cover
