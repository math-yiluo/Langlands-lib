import Langlands.Endoscopy.Classification.SwapCatalog
import Langlands.Endoscopy.CoTempered.StarField

/-! # Transport of the common character twist between Weil models -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered Matrix
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u v w i g r o l a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {V : Type l} [Group V] [TopologicalSpace V]
    {U : Type a} [Group U] [TopologicalSpace U]

namespace BlockModels
variable {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}
    {τ : ∀ b, ARep nonarchimedean U (B.C.dim b)} (M : B.BlockModels ρ) (N : B.BlockModels τ)
    (x : Key K)

/-- Change the common Weil group by comparing both models at one index. -/
def changeWeil : V ≃* U := (M.weil x.G x.field_eq).symm.trans (N.weil x.G x.field_eq)

/-- Transporting the full Arthur class of every block uses the same Weil map. -/
theorem transport_block (hc : Continuous (M.changeWeil N x).symm) (b : B.C.Block) :
    transportAClass (M.changeWeil N x) hc (aClassOf (ρ b)) = aClassOf (τ b) := by
  obtain ⟨A,hA⟩ := M.compare x.G x.field_eq b
  obtain ⟨C,hC⟩ := N.compare x.G x.field_eq b
  let f := A.symm.trans C
  let m : ComplexGL (B.C.dim b) := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f)
  refine Quotient.sound ⟨m, ?_⟩
  rintro ⟨⟨w,d⟩,z⟩
  obtain ⟨y,rfl⟩ := (N.weil x.G x.field_eq).surjective w
  change m * (ρ b).val ((M.weil x.G x.field_eq ((N.weil x.G x.field_eq).symm
    (N.weil x.G x.field_eq y)),d),z) = (τ b).val ((N.weil x.G x.field_eq y,d),z) * m
  rw [MulEquiv.symm_apply_apply]
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin m = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  apply Units.ext
  apply LinearMap.ext
  intro t
  change f (toLin' ((ρ b).val ((M.weil x.G x.field_eq y,d),z)).val t) =
    toLin' ((τ b).val ((N.weil x.G x.field_eq y,d),z)).val (f t)
  rw [hA,hC]
  let T := toLin' ((B.block x.G x.field_eq b).val ((y,d),z)).val
  change C (A.symm (A (T (A.symm t)))) = C (T (C.symm (C (A.symm t))))
  rw [A.symm_apply_apply, C.symm_apply_apply]

/-- A continuous inverse coordinate map suffices to pull back the twisting
character. Surjectivity preserves its image and thus its boundedness. -/
theorem transport_twists (hc : Continuous (M.changeWeil N x).symm)
    (tw : B.CommonTwist ρ) : B.CommonTwist τ := by
  intro η hη hd
  let e := M.changeWeil N x
  obtain ⟨ξ,hξ⟩ := tw η hη hd
  refine ⟨ξ.comp e.symm.toMonoidHom, fun b => ?_⟩
  obtain ⟨χ,hχ,rfl,ht⟩ := hξ b
  let χ' : U →ₜ* ℂˣ := ⟨χ.toMonoidHom.comp e.symm.toMonoidHom, χ.continuous.comp hc⟩
  have hχ' : IsCompact (closure (Set.range χ')) := by
    change IsCompact (closure (Set.range (χ ∘ e.symm)))
    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
    exact hχ
  refine ⟨χ',hχ',rfl,?_⟩
  rw [← M.transport_block N x hc, ← M.transport_block N x hc]
  exact congrArg (fun q : Σ n, AClass nonarchimedean V n =>
    (⟨q.1, transportAClass e hc q.2⟩ : Σ n, AClass nonarchimedean U n)) ht

end BlockModels

section Field
variable {P : StarPlace.{a,u} W} (N : StarFieldModels P B) (x : Key K)

/-- The field identification is a homeomorphism on the Weil group of any key. -/
theorem field_isInducing : Topology.IsInducing (N.models.weil x.G x.field_eq) := by
  have hg (G : Index (Quadratic W)) : Topology.IsInducing (ground G) := by
    cases G with
    | unitary _ _ => exact Topology.IsInducing.subtypeVal
    | _ => exact Topology.IsInducing.id
  apply Topology.IsInducing.subtypeVal.of_comp_iff.mp
  have hi : Topology.IsInducing (P.base ∘ ground x.G) := P.base.toHomeomorph.isInducing.comp (hg x.G)
  rw [← show Subtype.val ∘ N.models.weil x.G x.field_eq = P.base ∘ ground x.G from funext (N.agrees x)] at hi
  exact hi

theorem field_twists {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}
    (M : B.BlockModels ρ) (hc : Continuous (M.weil x.G x.field_eq))
    (tw : B.CommonTwist ρ) : B.CommonTwist N.rep := by
  let e := N.models.weil x.G x.field_eq
  apply M.transport_twists N.models x _ tw
  exact hc.comp (e.toEquiv.toHomeomorphOfIsInducing (field_isInducing N x)).symm.continuous

end Field

section Ordinary
variable {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none} {P : StarPlace.{a,u} W}

theorem OrdinaryCatalog.field_twists (M : B.OrdinaryCatalog) (N : StarFieldModels P B)
    (x : Key (W := W) none) : B.CommonTwist N.rep := by
  apply PacketTable.field_twists N x M.models _ M.commonTwist
  obtain ⟨G,h,ψ⟩ := x
  cases G with
  | unitary => cases h
  | _ => exact continuous_id

end Ordinary

section Quadratic
variable {q : Quadratic W} {B : PacketTable.{u,v,w,i,g,r,o} (some q)}
    {P : StarPlace.{a,u} W} {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E}

theorem BlockModels.field_twists_quadratic (R : ECR.WeilCatalog B.C s)
    (M : B.BlockModels (fun b => (R.realize b).out)) (N : StarFieldModels P B) (x : Key (some q))
    (hc : Continuous (M.weil x.G x.field_eq)) : B.CommonTwist N.rep :=
  field_twists N x M hc (commonTwist_quadratic R)

end Quadratic
end Langlands.Endoscopy.Classification.PacketTable
