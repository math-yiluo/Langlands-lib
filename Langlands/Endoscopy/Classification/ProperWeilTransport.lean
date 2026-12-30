import Langlands.Endoscopy.Classification.ProperUnitQuotient
import Langlands.Representation.Clifford.IrreduciblePullback

/-! # Transport of tensor catalogues and their specified twists -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind Langlands.Weil.Local Langlands.Correspondence
open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u v w i g r o l a f
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {V : Type l} [Group V] [TopologicalSpace V] {H : Type a} [Group H] [TopologicalSpace H]

namespace TensorCatalog
variable {B : PacketTable.{u,v,w,i,g,r,o} K}
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}

omit [TopologicalSpace V] [TopologicalSpace H] in
private theorem simple_pull {n : ℕ} (τ : V →* ComplexGL n) (e : H ≃* V)
    (hi : (matrixObject τ).IsIrreducible) :
    (matrixObject (τ.comp e.toMonoidHom)).IsIrreducible := by
  apply FiniteRepresentation.SplitDegree.isIrreducible_of_comp _ e.symm.toMonoidHom
  have h : (τ.comp e.toMonoidHom).comp e.symm.toMonoidHom = τ := by
    ext x
    simp
  exact (show (matrixObject ((τ.comp e.toMonoidHom).comp e.symm.toMonoidHom)).IsIrreducible
    from h.symm ▸ hi)

/-- Re-express the Weil representations in new coordinates. Both special linear
factors, the shape equivalence and the packet table are unchanged. -/
def rebase (M : B.TensorCatalog ρ) (e : H ≃ₜ* V) :
    B.TensorCatalog (fun b => transportARep e.toMulEquiv.symm e.continuous (ρ b)) where
  weil G h := (M.weil G h).trans e.toMulEquiv.symm
  compare G h b := by
    obtain ⟨A,hA⟩ := M.compare G h b
    refine ⟨A, fun w d z => ?_⟩
    change Matrix.toLin' ((ρ b).val ((e (e.symm (M.weil G h w)),d),z)).val = _
    rw [e.apply_symm_apply,hA]
  common G G' h h' w w' := (M.common G G' h h' w w').trans e.symm.injective.eq_iff.symm
  T := M.T
  rank := M.rank
  τ t := (M.τ t).comp e.toMulEquiv.toMonoidHom
  continuous t := (M.continuous t).comp e.continuous
  bounded t := by
    change IsCompact (closure (Set.range (M.τ t ∘ e)))
    rw [Set.range_comp,e.surjective.range_eq,Set.image_univ]
    exact M.bounded t
  simple t := simple_pull (M.τ t) e.toMulEquiv (M.simple t)
  shape := M.shape
  ldim := M.ldim
  adim := M.adim
  tensor b := by
    obtain ⟨j,hj⟩ := M.tensor b
    exact ⟨j,fun w => hj (e w)⟩
  irreducible := M.irreducible
  dual := M.dual
  good := M.good

end TensorCatalog

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
    {B : PacketTable.{u,v,w,i,f,max f r,o} K}

theorem ReciprocityTwists.congr {e : ReciprocityCandidate F} {U : UnitChart F B.C}
    {σ τ : ∀ b, ARep nonarchimedean (localWeilGroup F) (B.C.dim b)}
    (h : B.ReciprocityTwists σ e U) (he : ∀ b, aClassOf (τ b) = aClassOf (σ b)) :
    B.ReciprocityTwists τ e U := by
  intro η hη hs b
  obtain ⟨χ,hχ,hu,ht⟩ := h η hη hs b
  exact ⟨χ,hχ,hu,by rw [he,he]; exact ht⟩

section Quadratic
variable {E : Extension F} {s : QuadraticWeilLift F E} (R : ECR.WeilCatalog B.C s)
    (e : ReciprocityFamily F)
local notation "EP" => E.asPadicField (p := p)
local notation "eP" => intermediateReciprocityCandidate F e E
local notation "j" => standaloneWeilEquiv F E

/-- The unit chart fixes the twisting character on the standalone Weil group.
Allow any representatives of the original Arthur classes. -/
theorem quadratic_twists {U : UnitChart EP B.C}
    (hU : U.Realizes eP (UnitChart.standalone R.pull))
    {ρ : ∀ b, ARep nonarchimedean (weilSubgroup F E) (B.C.dim b)}
    (hρ : ∀ b, aClassOf (ρ b) = R.realize b) :
    B.ReciprocityTwists (F := EP)
      (fun b => transportARep (j).toMulEquiv.symm (j).continuous (ρ b)) eP U := by
  intro η hη hs b
  let χ := R.pull.character η hη
  have hc := (finite_selfDual_character χ s.action s.norm_action
    (R.pull.selfDual η hη hs)).isCompact.closure
  let χ' : localWeilGroup EP →ₜ* ℂˣ := ⟨χ.toMonoidHom.comp (j).toMonoidHom,
    χ.continuous.comp (j).continuous⟩
  have hc' : IsCompact (closure (Set.range χ')) := by
    change IsCompact (closure (Set.range (χ ∘ j)))
    rw [Set.range_comp,(j).surjective.range_eq,Set.image_univ]
    exact hc
  have ht : (⟨_,aClassOf (ρ (B.C.twist η b))⟩ : ECR.SizedArthur F E) =
      ⟨_,twistAClass χ hc (aClassOf (ρ b))⟩ := by
    rw [hρ,hρ]
    exact R.twist η hη hs b
  refine ⟨χ',hc',?_,?_⟩
  · ext z
    change (η (UnitChart.standalone R.pull z) : ℂ) = (η (U.units (reciprocityHom EP eP z)) : ℂ)
    rw [hU z]
  · exact congrArg (fun q : ECR.SizedArthur F E =>
      (⟨q.1,transportAClass (j).toMulEquiv.symm (j).continuous q.2⟩ :
        Σ n, AClass nonarchimedean (localWeilGroup EP) n)) ht

end Quadratic
end Langlands.Endoscopy.Classification.PacketTable
