import Langlands.Endoscopy.Weighted.DiagonalToralLift

/-! # Descent of generic lifts down a Galois tower -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard Ngo InvariantCoordinates
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 13000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] (B : R.DiagonalModel π n)
    (F E T L : Type*) [Field F] [Field E] [Field T] [Field L]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E]
    [Algebra F T] [Algebra E T] [IsScalarTower F E T]
    [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [Algebra T L] [IsScalarTower F T L] [IsScalarTower E T L] [IsGalois F T]

theorem projection_restrictNormal (τ : Gal(L/F)) :
    B.projection F E T (τ.restrictNormal T) = B.projection F E L τ := by
  have := B.twist.P.deck_isGalois true F E
  exact congrArg (fun γ => B.twist.d ((B.twist.P.deckEquiv true F E).symm γ))
    (IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply E T τ).symm

namespace GenericLift
variable {B F E L T} [Algebra B.k L] [Algebra (B.twist.P.rationalPatch true) L]
    [Algebra B.k T] [Algebra (B.twist.P.rationalPatch true) T]
    [IsScalarTower B.k T L] [IsScalarTower (B.twist.P.rationalPatch true) T L]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (G : B.GenericLift F E L x)
    (Y : ToralPoint D T) (hY : ∀ χ, algebraMap T L (Y χ) = G.vector χ)

include hY in
omit [Algebra F T] [Algebra E T] [IsScalarTower F E T] [IsScalarTower F T L]
  [IsScalarTower E T L] [IsGalois F T] in
theorem descend_image : R.endoscopicChart.point B.k Y =
    B.twist.P.genericPoint true T B.data.T x := by
  let i := IsScalarTower.toAlgHom B.k T L
  have h : i.toRingHom.toAddMonoidHom.toIntLinearMap.comp Y = G.vector := LinearMap.ext hY
  have e : i.comp (R.endoscopicChart.point B.k Y) =
      i.comp (B.twist.P.genericPoint true T B.data.T x) := by
    rw [← LeviQuotientChart.point_comp, h, G.image]
    apply point_ext B.data.T
    intro j
    rw [AlgHom.comp_apply, DiagonalPencil.genericPoint_generator,
      DiagonalPencil.genericPoint_generator]
    exact IsScalarTower.algebraMap_apply (B.twist.P.rationalPatch true) T L _
  exact AlgHom.ext fun f => i.injective (DFunLike.congr_fun e f)

variable [Normal F L] (a : Gal(T/F) →* (D.X ≃ₗ[ℤ] D.X))
    (ha : ∀ τ : Gal(L/F), a (τ.restrictNormal T) = G.descent.action τ)

include ha in
omit [Algebra B.k T] [Algebra (B.twist.P.rationalPatch true) T] [IsScalarTower B.k T L]
  [IsScalarTower (B.twist.P.rationalPatch true) T L] [Normal F L] in
theorem descend_elliptic : ∃ τ : Gal(T/E), a (τ.restrictScalars F) ∈ leviWeyl D S ∧
    IsLeviElliptic S (a (τ.restrictScalars F)) := by
  have := IsGalois.tower_top_of_isGalois F E T
  obtain ⟨τ, hw, he⟩ := G.elliptic
  have hr : (τ.restrictNormal T).restrictScalars F = (τ.restrictScalars F).restrictNormal T := by
    apply AlgEquiv.ext
    intro y
    apply (algebraMap T L).injective
    exact (τ.restrictNormal_commutes T y).trans
      ((τ.restrictScalars F).restrictNormal_commutes T y).symm
  refine ⟨τ.restrictNormal T, ?_⟩
  rw [hr, ha]
  exact ⟨hw, he⟩

/-- Descend the generic lift when its vector is defined over the lower
field and its action factors through restriction to that field. -/
def descend (hY : ∀ χ, algebraMap T L (Y χ) = G.vector χ)
    (ha : ∀ τ : Gal(L/F), a (τ.restrictNormal T) = G.descent.action τ) : B.GenericLift F E T x where
  vector := Y
  regular := by
    intro i hi
    exact G.regular i ((hY _).symm.trans ((congrArg (algebraMap T L) hi).trans (map_zero _)))
  image := G.descend_image Y hY
  descent := {
    action := a
    coset := by
      intro τ
      obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
      change ∃ w ∈ leviWeyl D S, a (γ.restrictNormal T) =
        w * (ρ (B.projection F E T (γ.restrictNormal T))).weightEquiv
      rw [ha, B.projection_restrictNormal F E T L]
      exact G.descent.coset γ
    evaluate := by
      intro τ χ
      obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
      change Y (a (γ.restrictNormal T) χ) = γ.restrictNormal T (Y χ)
      apply (algebraMap T L).injective
      rw [ha, hY, AlgEquiv.restrictNormal_commutes, hY, G.descent.evaluate] }
  elliptic := G.descend_elliptic a ha

theorem descend_action (τ : Gal(L/F)) :
    (G.descend Y a hY ha).descent.action (τ.restrictNormal T) = G.descent.action τ := ha τ

end GenericLift
end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
