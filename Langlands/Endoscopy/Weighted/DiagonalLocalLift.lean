import Langlands.Endoscopy.Weighted.DiagonalToralLift
import Langlands.Endoscopy.Weighted.ToralGaloisRestriction
import Langlands.Endoscopy.Weighted.DiagonalEquation

/-! # The local toral lift at the twisted branch -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.GenericLift
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L]

local notation "Ω" => SeparableClosure Q

variable [Algebra B.k L] [Algebra (B.twist.P.rationalPatch true) L]
    [IsScalarTower (B.twist.P.rationalPatch true) E L]
    [IsScalarTower B.k (B.twist.P.rationalPatch true) L] [IsGalois F L]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (G : B.GenericLift F E L x)

/-- The generic toral vector in the local separable closure. -/
def localVector : ToralPoint D Ω :=
  (B.twist.localExtensionAlg true F E L).toRingHom.toAddMonoidHom.toIntLinearMap.comp G.vector

theorem localVector_regular : ToralRegular G.localVector :=
  fun i => (map_ne_zero (B.twist.localExtensionAlg true F E L)).mpr (G.regular i)

theorem localVector_image : R.endoscopicChart.point B.k G.localVector =
    B.twist.P.localPoint B.twist.E B.data.T x := by
  rw [localVector, LeviQuotientChart.point_comp, G.image, B.twist.localExtension_localPoint]

theorem localVector_orbit (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {c : RegularParameter π ρ S} (hc : B.Represents x c) : toralOrbit S G.localVector = c.val := by
  obtain ⟨Y, hY⟩ := toralOrbit_surjective S c.val
  have hf := R.endoscopicChart.regularFibres_of_unit B.k hW
  have hd : B.twist.P.localPoint B.twist.E B.data.T x
      (Ngo.rootDiscriminant B.k R.endoscopicDatum) ≠ 0 := by
    rw [← G.localVector_image, LeviQuotientChart.point_discriminant]
    exact ToralPoint.leviProduct_ne_zero G.localVector_regular
  exact ((hf _ hd).2 G.localVector Y G.localVector_image (hc Y hY)).trans hY

/-- The lattice action restricted at the twisted branch. -/
def localAction : ToralGaloisAction (ρ.comp π.proj) S G.localVector :=
  G.descent.restrict (B.twist.localExtensionAlg true F E L).toRingHom
    (B.twist.localRestriction true F E L).toMonoidHom (ρ.comp π.proj)
    (B.twist.localRestriction_apply true F E L) fun τ => by
      apply congrArg ρ
      exact DFunLike.congr_fun (B.twist.comp_deckProj_localRestriction true F E L) τ

/-- The same representation viewed with the original Levi root action. -/
def originalAction : ToralGaloisAction (σ.comp π.proj) M G.localVector :=
  G.localAction.enlarge R.subset (fun τ => R.weight_twist (π.proj τ))

variable {T : CommGroupScheme (Spec (CommRingCat.of Q))} {e : D.X ≃ₗ[ℤ] geometricCharacters T}

theorem latticeAction_endoscopic (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (he : ToralChart S ρ π.proj G.localVector e) (τ : Gal(Ω/Q)) :
    latticeAction e τ = (G.descent.action (B.twist.localRestriction true F E L τ)).toLinearMap :=
  G.localAction.latticeAction_eq G.localVector_regular hW he τ

theorem latticeAction_original (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (he : ToralChart M σ π.proj G.localVector e) (τ : Gal(Ω/Q)) :
    latticeAction e τ = (G.descent.action (B.twist.localRestriction true F E L τ)).toLinearMap :=
  G.originalAction.latticeAction_eq G.localVector_regular hW he τ

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.GenericLift
