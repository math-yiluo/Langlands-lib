import Langlands.Stabilization.Coefficient.Global
import Langlands.GroupScheme.Rational.RelativeCentralDirections

/-! # Endoscopic coefficient of the local twisted trace formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local

open GroupScheme GroupScheme.RealTorusSpace Endoscopy.Data Endoscopy.Parameter

universe u v

variable {F : Type u} [Field F] {M : GroupScheme (Spec (CommRingCat.of F))}
  {θ : M ≅ M}

/-- The action on the maximal split subtorus of the centre of `M`. -/
structure SplitCentreAction (θ : M ≅ M) where
  A : CommGroupScheme (Spec (CommRingCat.of F))
  i : A.toGrp ⟶ M
  split : IsSplitComponent i
  twist : A ≅ A
  restricts : CommGroupScheme.groupHom twist.hom ≫ i = i ≫ θ.hom

namespace SplitCentreAction

variable (S : SplitCentreAction θ)

/-- Integral action on `X_*(A_M)` by postcomposition. -/
def onCocharacters : cocharacterLattice S.A ≃ₗ[ℤ] cocharacterLattice S.A :=
  LinearEquiv.ofLinearMap (cocharacterMapInt S.twist.hom) (cocharacterMapInt S.twist.inv)
    (by ext x; change (x ≫ S.twist.inv) ≫ S.twist.hom = x; simp)
    (by ext x; change (x ≫ S.twist.hom) ≫ S.twist.inv = x; simp)

/-- Real absolute determinant on the quotient of `𝔞_M` by its fixed subspace. -/
def determinant : ℝ := Coefficient.quotientDet ℝ S.onCocharacters

/-- The split centre with its trivial action for the identity twist. -/
def ordinary {A : CommGroupScheme (Spec (CommRingCat.of F))} (i : A.toGrp ⟶ M)
    (hi : IsSplitComponent i) : SplitCentreAction (Iso.refl M) where
  A := A
  i := i
  split := hi
  twist := Iso.refl A
  restricts := by change 𝟙 _ ≫ i = i ≫ 𝟙 _; simp

theorem determinant_ordinary {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : A.toGrp ⟶ M) (hi : IsSplitComponent i) : (ordinary i hi).determinant = 1 := by
  have he : (ordinary i hi).onCocharacters.toLinearMap = 1 := by
    apply LinearMap.ext
    intro z
    exact Category.comp_id z
  unfold determinant Coefficient.quotientDet
  let d := LinearMap.baseChange ℝ (1 - (ordinary i hi).onCocharacters.toLinearMap)
  have hd : d = 0 := by
    dsimp only [d]
    rw [he, sub_self, LinearMap.baseChange_zero]
  have : Subsingleton (_ ⧸ d.ker) := Submodule.Quotient.subsingleton_iff.mpr (by rw [hd, LinearMap.ker_zero])
  simp [he]
  rw [Module.finrank_zero_of_subsingleton, pow_zero]

end SplitCentreAction

variable {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n}

/-- The factor `i(M̃,M′)` of Mœglin–Waldspurger X.3.1. -/
def endoscopicCoefficient (S : SplitCentreAction θ)
    (D : {D : EndoscopicDatum L a // D.IsElliptic}) : ℝ :=
  S.determinant⁻¹ * (Coefficient.componentOrder D.val.AutModDual : ℝ)⁻¹ *
    (Coefficient.delta D.val : ℝ)

end Langlands.Stabilization.Local
