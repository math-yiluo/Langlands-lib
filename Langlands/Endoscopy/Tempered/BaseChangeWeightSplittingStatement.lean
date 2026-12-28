import Langlands.Endoscopy.TransferFactor.Toral
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Lie.TangentGaloisTransport

/-! # The rational toral and root summands of a Lie kernel -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Classical

universe u
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 200000

/-- For a torus morphism split over a Galois extension, the rational Lie
kernel splits along the geometric zero and nonzero weights. The canonical
inclusion realizes both summands by fixed vectors spanning over the extension. -/
def BaseChangeWeightSplittingStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsGalois F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G),
    let b := algebraBaseMap F K
    let GK := (GroupScheme.baseChange b).obj G
    let TK := (CommGroupScheme.baseChange b).obj T
    let j := (GroupScheme.baseChange b).map i
    letI : IsAffineHom GK.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
    letI : LocallyOfFiniteType GK.X.hom :=
      inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
    let ρ := characterLattice.galoisRepresentation F K T
    let U := weightSpace (T := TK) (G := GK) j
    let τ := baseChangeGaloisEquiv F K G
    IsSplitTorus TK.toGrp → ∀ R : Finset (characterLattice TK), IsGaloisRootSet ρ R →
      (∀ α, α ≠ 0 → U α ≠ ⊥ → α ∈ R) →
      let V := Additive (lieKernel G F)
      let L := Additive (lieKernel GK K)
      letI : Module F L := Module.compHom L (algebraMap F K)
      letI : IsScalarTower F K L := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
      ∃ inc : V →ₗ[F] L, (∀ v, inc v = (baseChangeFixedLieEquiv F K G v).val) ∧
        Function.Injective inc ∧ (∀ σ v, τ σ (inc v) = inc v) ∧
        (∀ σ x y, τ σ ⁅x, y⁆ = ⁅τ σ x, τ σ y⁆) ∧
        (∀ σ α, ∀ x ∈ U α, τ σ x ∈ U (ρ σ α)) ∧
        let A := U 0
        let B := ⨆ α : R, U α
        let S := (A.restrictScalars F).comap inc
        let W := (B.restrictScalars F).comap inc
        IsCompl S W ∧ Submodule.span K (Set.range (inc.comp S.subtype)) = A ∧
          Submodule.span K (Set.range (inc.comp W.subtype)) = B

end Langlands.Endoscopy.Tempered
