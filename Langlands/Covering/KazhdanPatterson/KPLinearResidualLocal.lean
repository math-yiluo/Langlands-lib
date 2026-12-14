import Langlands.Covering.KazhdanPatterson.KPLinearLocalCommutation
import Langlands.Covering.KazhdanPatterson.KPLinearAbelianSmoothing
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

open Langlands.Analysis RestrictedTensor
open scoped _root_.InnerProductSpace
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

section Discrete
variable {H E : Type} [Group H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (ρ : Representation ℂ H E) (hn : ∀ a x, ‖ρ a x‖ = ‖x‖)
  (Q : Submodule ℂ E) (hc : IsClosed (Q : Set E)) (hi : ∀ a, ∀ x ∈ Q, ρ a x ∈ Q)
  (hd : Q ≤ discretePart ρ)

include hn hc hi hd in
/-- A bounded map vanishing on all irreducible summands contained in a closed invariant
part of the discrete spectrum vanishes on that part. -/
theorem kpDiscrete_vanish (T : E →L[ℂ] E)
    (h : ∀ V, IsIrreducibleSubrepresentation ρ V → V ≤ Q → ∀ v ∈ V, T v = 0) :
    ∀ x ∈ Q, T x = 0 := by
  let S := {V : Submodule ℂ E | IsIrreducibleSubrepresentation ρ V ∧ V ≤ Q}
  let W := (sSup S).topologicalClosure
  have hwc : IsClosed (W : Set E) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace W := hwc.completeSpace_coe
  have hwq : W ≤ Q := Submodule.topologicalClosure_minimal _ (sSup_le fun _ hV => hV.2) hc
  have hwi : ∀ a, ∀ x ∈ W, ρ a x ∈ W :=
    topologicalClosure_sSup_invariant ρ hn S (fun _ hV => hV.1.2.2.1)
  have hb : Q ⊓ Wᗮ = ⊥ := by
    by_contra hne
    obtain ⟨V, hV, hle⟩ := exists_irreducible_le_of_le_discretePart ρ hn (Q := Q ⊓ Wᗮ)
      (hc.inter W.isClosed_orthogonal)
      (fun a x hx => ⟨hi _ _ hx.1, orthogonal_invariant hn hwi a x hx.2⟩) hne
      (inf_le_left.trans hd)
    have hvw : V ≤ W := (le_sSup (s := S) (show V ∈ S from ⟨hV, hle.trans inf_le_left⟩)).trans
      (Submodule.le_topologicalClosure _)
    exact hV.2.1 (eq_bot_mono (le_inf hvw (hle.trans inf_le_right)) W.inf_orthogonal_eq_bot)
  have hk : W ≤ T.ker := Submodule.topologicalClosure_minimal _
    (sSup_le fun V hV => fun x hx => h V hV.1 hV.2 x hx) T.isClosed_ker
  intro x hx
  have he : x - W.starProjection x ∈ Q ⊓ Wᗮ :=
    ⟨Q.sub_mem hx (hwq (W.starProjection_apply_mem _)), W.sub_starProjection_mem_orthogonal _⟩
  rw [hb, Submodule.mem_bot, sub_eq_zero] at he
  exact hk (he.symm ▸ W.starProjection_apply_mem x : x ∈ W)

end Discrete

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

/-- For each noncuspidal irreducible summand, local commutators act trivially
outside a finite set which may depend on the summand. -/
def KPRankTwoLocalResidualStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    let G₂ := GroupScheme.GeneralLinear.groupScheme (Fin (1+1)) (CommRingCat.of F)
    let h₂ := isConnectedReductive_generalLinear F (Fin (1+1))
    ∀ V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G₂)),
      IsIrreducibleSubrepresentation (canonicalL2RightAction F G₂ centralSplitTorusCharacter h₂) V →
      ¬ V ≤ canonicalFullAEL2CuspidalSubmodule F G₂ centralSplitTorusCharacter parabolicDynamic h₂ →
      KPLocalCommutatorsTrivial F (1+1) h₂ V

theorem kpRankTwoResidualCommutativity_of_local (h : KPRankTwoLocalResidualStatement) :
    KPRankTwoResidualCommutativityStatement := by
  intro F _ _ G₂ h₂ T a b
  let Q := kpResidualSpace F G₂ parabolicDynamic h₂
  let C := canonicalFullAEL2CuspidalSubmodule F G₂ centralSplitTorusCharacter parabolicDynamic h₂
  let ρ := canonicalL2RightAction F G₂ centralSplitTorusCharacter h₂
  have hc : IsClosed (Q : Set (Lp ℂ 2 (canonicalMeasure F G₂))) :=
    (completeSpace_coe_iff_isComplete.mp (inferInstance : CompleteSpace Q)).isClosed
  have hk := kpDiscrete_vanish ρ (norm_canonicalL2RightAction h₂) Q hc
    (kpResidualSpace_invariant F G₂ parabolicDynamic h₂) inf_le_left
    ((T a ∘L T b) - (T b ∘L T a))
  have hz : ∀ V, IsIrreducibleSubrepresentation ρ V → V ≤ Q → ∀ v ∈ V,
      ((T a ∘L T b) - (T b ∘L T a)) v = 0 := by
    intro V hV hv v hx
    have hnc : ¬ V ≤ C := fun hle => hV.2.1
      (eq_bot_mono (le_inf hle (hv.trans inf_le_right)) C.inf_orthogonal_eq_bot)
    exact sub_eq_zero.mpr ((h F V hV hnc).commute F (1+1) h₂ hV.1 hV.2.2.1 a b v hx)
  exact fun x hx => sub_eq_zero.mp (hk hz x hx)

end Langlands.KazhdanPatterson
