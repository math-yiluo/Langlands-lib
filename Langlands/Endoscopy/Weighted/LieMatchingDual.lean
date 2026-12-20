import Langlands.Endoscopy.Weighted.LieLatticeEvaluation
import Langlands.Endoscopy.Weighted.DescendedTorusPairing

/-! # The matched dual point and the sign of the Lie character -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open LocalDuality Multiplicative Nonstandard StableOrbit Ramification.Local
open scoped _root_.CategoryTheory.MonObj

universe u i j

variable {F E K : Type u} [Field F] [Field E] [Algebra F E] [IsGalois F E]
  [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  {D : BasedDatum.{i,j,j}} (A : LieTorusTwist D (E ≃ₐ[F] E))
  (hE : IsSplitTorus (baseChanged F E T).toGrp)
  (ident : D.Y ≃+ latticeRepresentation F E T)
  (ht : ∀ g y, ident (A.original g y) = (latticeRepresentation F E T).ρ g (ident y))

namespace LieTorusTwist

include ht in
theorem extendIdentification_smul (τ : K ≃ₐ[F] K) (y : D.Y) :
    extendIdentification T hE ident K (A.original (τ.restrictNormal E) y) =
      torusAction F K T τ (extendIdentification T hE ident K y) := by
  change cocharacterLattice.towerExtension F E K T (ident (A.original _ y)) = _
  rw [ht]
  exact cocharacterLattice.towerExtension_galois F E K T hE (τ.restrictNormal E) τ
    (fun z => (τ.restrictNormal_commutes E z).symm) (ident y)

/-- Transport a fixed dual point from matching coordinates, independently
of the choice of Lie orbit factor. -/
def dualEquiv (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K] [Algebra E K]
    [IsScalarTower F E K] : fixedDual A.original ≃* fixedDual (torusAction F K T) where
  toFun κ := ⟨κ.val.comp (extendIdentification T hE ident K).symm.toAddMonoidHom.toMultiplicative, by
    intro τ ν
    obtain ⟨y, rfl⟩ := (extendIdentification T hE ident K).surjective ν
    rw [← A.extendIdentification_smul T hE ident ht]
    let e := extendIdentification T hE ident K
    change κ.val (ofAdd (e.symm (e (A.original (τ.restrictNormal E) y)))) =
      κ.val (ofAdd (e.symm (e y)))
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact κ.property _ _⟩
  invFun s := ⟨s.val.comp (extendIdentification T hE ident K).toAddMonoidHom.toMultiplicative, by
    intro g y
    have surj : Function.Surjective (fun τ : K ≃ₐ[F] K => τ.restrictNormal E) :=
      AlgEquiv.restrictNormalHom_surjective K
    obtain ⟨τ, rfl⟩ := surj g
    change s.val (ofAdd (extendIdentification T hE ident K (A.original (τ.restrictNormal E) y))) = _
    rw [A.extendIdentification_smul T hE ident ht]
    exact s.property _ _⟩
  left_inv κ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    let e := extendIdentification T hE ident K
    exact congrArg (fun y => κ.val (ofAdd y)) (e.symm_apply_apply x.toAdd)
  right_inv s := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    let e := extendIdentification T hE ident K
    exact congrArg (fun y => s.val (ofAdd y)) (e.apply_symm_apply x.toAdd)
  map_mul' _ _ := rfl

variable [IsSepClosure F K]

theorem dualEquiv_apply (κ : fixedDual A.original) (y : D.Y) :
    (A.dualEquiv T hE ident ht K κ).val (ofAdd (extendIdentification T hE ident K y)) = κ.val (ofAdd y) :=
  congrArg (fun v => κ.val (ofAdd v)) ((extendIdentification T hE ident K).symm_apply_apply y)

theorem dualEquiv_eq_iff (κ : fixedDual A.original) (s : fixedDual (torusAction F K T)) :
    A.dualEquiv T hE ident ht K κ = s ↔
      ∀ y, s.val (ofAdd (extendIdentification T hE ident K y)) = κ.val (ofAdd y) := by
  constructor
  · rintro rfl
    exact A.dualEquiv_apply T hE ident ht κ
  · intro h
    apply Subtype.ext
    apply MonoidHom.ext
    intro ν
    obtain ⟨ν, rfl⟩ := ofAdd.surjective ν
    obtain ⟨y, rfl⟩ := (extendIdentification T hE ident K).surjective ν
    exact (A.dualEquiv_apply T hE ident ht κ y).trans (h y).symm

end LieTorusTwist

section
variable [IsSepClosure F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (hT : IsTorus T.toGrp)

/-- The positive restricted character at `s` equals the inverse Lie
pairing evaluated at the inverse dual point. -/
theorem lieTorusCharacter_inv (s : fixedDual (torusAction F K T)) :
    lieTorusCharacter F K T hT s⁻¹ = descendedTate F K T hT s :=
  descendedTate_inv F K T hT s

/-- Identify the character on any fixed dual point with the specified
values on the matching cocharacters. -/
theorem LieTorusTwist.lie_character (κ : fixedDual A.original) (s : fixedDual (torusAction F K T))
    (hs : ∀ y, s.val (ofAdd (LieTorusTwist.extendIdentification T hE ident K y)) = κ.val (ofAdd y)) :
    lieTorusCharacter F K T hT (A.dualEquiv T hE ident ht K κ)⁻¹ = descendedTate F K T hT s := by
  rw [(A.dualEquiv_eq_iff T hE ident ht κ s).mpr hs, lieTorusCharacter_inv]

end

namespace LieMatchingChart
variable {T A} [IsSepClosure F K] [IsAlgClosed K] [ValuativeRel F] [TopologicalSpace F]
  {S : Type*} [Group S] [MulDistribMulAction (K ≃ₐ[F] K) S]
  {V : Type*} [MulAction (K ≃ₐ[F] K) V] [MulAction S V] [SMulDistribClass (K ≃ₐ[F] K) S V]
  {x : MulAction.fixedPoints (K ≃ₐ[F] K) V}
  {d : LieOrbitFactor S x (affinePoints T.toGrp (CommAlgCat.of F K))}
  {hc : Subgroup.center S ≤ isotropy S x}
  (C : LieMatchingChart T A d hc) (O : LocalField.TopologicalData F E)
  (hpin : ∀ g : inertia O F, A.pin g.val = 1)

/-- The inertia calculation uses precisely the original fixed parameter. -/
theorem dualPoint (κ : fixedDual A.original) :
    (C.inertiaData O hpin).dualPoint (A.dualEquiv T C.split C.ident C.transport K κ) = κ.val := by
  apply MonoidHom.ext
  intro y
  exact A.dualEquiv_apply T C.split C.ident C.transport κ y.toAdd

end LieMatchingChart
end Langlands.Endoscopy.Weighted
