import Langlands.Endoscopy.Rigid.Global.TorusCoefficients
import Langlands.Endoscopy.Rigid.ReductiveLattice
import Langlands.Endoscopy.Rigid.ReductiveLatticeMap

/-! # Coefficient pairs for the reductive cocharacter functor -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {X Y : ReductiveObject F} {T : TorusObject F}
  (hX : X.IsValid K) (hY : Y.IsValid K)

/-- The geometric fundamental group of `G/Z`, with the image of `π₁(G)`
as the subgroup used for the augmentation relations and the support condition. -/
def reductiveCoefficients : CocharacterData Gal(K/F)
    (fundamentalGroup F X.Gbar K hX.reductive_bar) where
  act := fundamentalGroupGalois F X.Gbar K hX.reductive_bar
  inner := LinearMap.range (fundamentalGroupMap F K _ _ hX.reductive hX.reductive_bar X.q)
  stable σ y hy := by
    obtain ⟨x, rfl⟩ := hy
    exact ⟨fundamentalGroupGalois F X.G K hX.reductive σ x,
      (algebraicFundamentalGroupMap F K _ _ hX.reductive hX.reductive_bar
        _ _ X.q).2.2.1 σ x⟩

/-- The map of coefficient pairs for a commuting square of reductive quotients. -/
def reductiveCoefficientMap (f : X.G ⟶ Y.G) (b : X.Gbar ⟶ Y.Gbar)
    (sq : X.q ≫ b = f ≫ Y.q) : (reductiveCoefficients hX).Hom (reductiveCoefficients hY) where
  lin := fundamentalGroupMap F K _ _ hX.reductive_bar hY.reductive_bar b
  comm := ReductiveObject.equivariant hX hY b
  inner _ hx := by
    obtain ⟨x, rfl⟩ := hx
    exact ⟨_, (ReductiveObject.square hX hY f b sq x).symm⟩

/-- The map from torus coefficients uses the canonical comparison with
the algebraic fundamental group before applying the map into `G/Z`. -/
def torusToReductiveCoefficients (hT : T.IsValid K) (f : T.S.toGrp ⟶ X.G)
    (b : T.Sbar.toGrp ⟶ X.Gbar) (sq : CommGroupScheme.groupHom T.q ≫ b = f ≫ X.q) :
    (torusCoefficients K T.q).Hom (reductiveCoefficients hX) where
  lin := (LocalDuality.torusFundamentalMap F K _ hT.isTorus_bar _ hX.reductive_bar b).toLinearMap
  comm σ y :=
    Representation.IntertwiningMap.isIntertwining _ _
      (LocalDuality.torusFundamentalMap F K _ hT.isTorus_bar _ hX.reductive_bar b) σ y
  inner _ hx := by
    obtain ⟨x, rfl⟩ := hx
    exact ⟨_, (ReductiveLattice.fromTorusLattice_square hT hX sq x).symm⟩

theorem reductiveCoefficients_full :
    (reductiveCoefficients hX).fullAugmentation = augmentationImageRed hX := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, _, ⟨y, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨σ, y, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨σ, y, rfl⟩
    exact Submodule.subset_span ⟨σ, _, ⟨y, rfl⟩, rfl⟩

/-- The target of summation in the global reductive diagram. -/
def reductiveObstructionEquiv :
    (reductiveCoefficients hX).Obstruction ≃ₗ[ℤ] ↥(Submodule.torsion ℤ (YbarPlusRed hX)) :=
  torsionEquiv (Submodule.quotEquivOfEq _ _ (reductiveCoefficients_full hX))

variable [NumberField F]

theorem exists_reductive_splitting_index (h : X.IsValid (AlgebraicClosure F)) :
    ∃ i : Index F, i.Splits (reductiveCoefficients h) := by
  obtain ⟨j, hj⟩ := ReductiveLattice.exists_level_fixes_fundamental
    (K := AlgebraicClosure F) h.reductive_bar
  refine ⟨⟨j, ∅⟩, fun σ τ he => ?_⟩
  have hm : σ⁻¹ * τ ∈ (j.subgroup : Subgroup Gal(AlgebraicClosure F/F)) :=
    (QuotientGroup.eq (s := (j.subgroup : Subgroup Gal(AlgebraicClosure F/F)))).mp he
  apply LinearMap.ext
  intro y
  let ρ := fundamentalGroupGalois F X.Gbar (AlgebraicClosure F) h.reductive_bar
  change ρ σ y = ρ τ y
  calc
    _ = ρ σ (ρ (σ⁻¹ * τ) y) := congrArg (ρ σ) (hj _ hm y).symm
    _ = ρ (σ * (σ⁻¹ * τ)) y := by rw [map_mul ρ σ (σ⁻¹ * τ)]; rfl
    _ = _ := by rw [mul_inv_cancel_left]

end Langlands.Endoscopy.Rigid.Global
