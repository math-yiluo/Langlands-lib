import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CompletionLisse
import Langlands.Correspondence.Laumon.CompletionRamificationProof
import Langlands.Correspondence.Laumon.FieldMonodromy.FiniteEtale
import Langlands.Correspondence.Laumon.FieldMonodromyTwist
import Langlands.Correspondence.Laumon.UnramifiedLinesReduction

/-! # Unramified character lines on the completed ends -/

noncomputable section
set_option autoImplicit false
universe u

namespace Langlands.Henniart.Laumon

open _root_.AlgebraicGeometry CategoryTheory FiniteRepresentation LocalNumerical

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "X" => LaurentSeries k
local notation "ΩX" => SeparableClosure X
local notation "K" => endField k
local notation "ΩK" => endGenericClosure k

local instance : Algebra k (endField k) :=
  ((endRing k).subtype.comp (endConstantHom k)).toAlgebra

attribute [local instance] endClosureConstantAlgebra

local instance : IsScalarTower k (endField k) (endGenericClosure k) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- The line on the completed end obtained by pulling the unramified
line on the constants through the henselian end. -/
def completedUnramifiedLine (χ : ladicUnramifiedCharacters X ΩX ℓ) (e : FourierEnd) :
    ProEtale.LisseSheaf ℓ (Spec (.of X)) :=
  (endCompletionLisseFunctor k ℓ).obj
    ((unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k e))

/-- The successive pullbacks agree with pullback along the composite map to the constants. -/
def completedUnramifiedLinePullbackIso (χ : ladicUnramifiedCharacters X ΩX ℓ) (e : FourierEnd) :
    (unramifiedLine k ℓ χ).upperStar ℓ (endCompletionMap k ≫ puncturedEndToBase k e) ≅
      completedUnramifiedLine k ℓ χ e :=
  ObjectProperty.isoMk _
    ((ProEtale.adicUpperStarComp ℓ (endCompletionMap k) (puncturedEndToBase k e)).app
      (unramifiedLine k ℓ χ).obj)

/-- The completed unramified line has rank one and the given scalar monodromy
on the actual completed absolute Galois group. -/
theorem completedUnramifiedLine_rank_monodromy
    (χ : ladicUnramifiedCharacters X ΩX ℓ) (e : FourierEnd) :
    (fieldMonodromyRepresentation ℓ X ΩX (completedUnramifiedLine k ℓ χ e)).rank = 1 ∧
      ∀ g v, fieldMonodromy ℓ X ΩX (completedUnramifiedLine k ℓ χ e) g v =
        (χ.val g : PadicAlgCl ℓ) • v := by
  let G := unramifiedLine k ℓ χ
  let H := G.upperStar ℓ (puncturedEndToBase k e)
  obtain ⟨hRank, hχ, _⟩ := unramifiedLineMonodromy_of_comparisons
    finiteEtaleFieldMonodromy henselianCompletionRamification k ℓ χ
  let i : AlgebraicClosure k →ₐ[k] ΩK := by
    let : IsSepClosed ΩK := IsSepClosure.sep_closed (endField k)
    exact IsSepClosed.lift
  let t := fieldMonodromyBaseChange (L := K) (l := ℓ) i G
  have hRankH : (fieldMonodromyRepresentation ℓ K ΩK H).rank = 1 :=
    t.finrank_eq.symm.trans hRank.1
  refine ⟨(rank_endCompletionLisseFunctor_obj k ℓ H).trans hRankH, ?_⟩
  intro g v
  let b := endCompletionMonodromyEquiv k ℓ H
  obtain ⟨x, rfl⟩ := b.toLinearEquiv.surjective v
  have hb := LinearMap.congr_fun (b.isIntertwining' g) x
  change b.toLinearEquiv (fieldMonodromy ℓ K ΩK H (completionRestriction k g) x) =
    fieldMonodromy ℓ X ΩX (completedUnramifiedLine k ℓ χ e) g (b.toLinearEquiv x) at hb
  exact hb.symm.trans ((congrArg b.toLinearEquiv (hχ e g x)).trans (b.toLinearEquiv.map_smul _ _))

/-- Monodromy of the tensor product of a lisse sheaf on the completed end with the
completed unramified line of `χ` is the twist by `χ` of the monodromy of the sheaf. -/
def completedUnramifiedLineTensorEquiv (χ : ladicUnramifiedCharacters X ΩX ℓ) (e : FourierEnd)
    (G : ProEtale.LisseSheaf ℓ (Spec (.of X))) :
    FiniteRepresentation.Equiv
      (fieldMonodromyRepresentation ℓ X ΩX
        (fieldLisseTensor ℓ G (completedUnramifiedLine k ℓ χ e)))
      (FiniteRepresentation.twist χ.val.toMonoidHom (fieldMonodromyRepresentation ℓ X ΩX G)) :=
  fieldMonodromyTensorLineEquiv ℓ G (completedUnramifiedLine k ℓ χ e) χ.val.toMonoidHom
    (completedUnramifiedLine_rank_monodromy k ℓ χ e).1
    (completedUnramifiedLine_rank_monodromy k ℓ χ e).2

/-- Tensoring with the completed unramified line preserves and reflects simplicity. -/
theorem simple_fieldLisseTensor_completedUnramifiedLine_iff
    (χ : ladicUnramifiedCharacters X ΩX ℓ) (e : FourierEnd)
    (G : ProEtale.LisseSheaf ℓ (Spec (.of X))) :
    Simple (fieldLisseTensor ℓ G (completedUnramifiedLine k ℓ χ e)) ↔ Simple G :=
  simple_fieldLisseTensor_iff ℓ G (completedUnramifiedLine k ℓ χ e) χ.val.toMonoidHom
    (completedUnramifiedLine_rank_monodromy k ℓ χ e).1
    (completedUnramifiedLine_rank_monodromy k ℓ χ e).2

end Langlands.Henniart.Laumon
