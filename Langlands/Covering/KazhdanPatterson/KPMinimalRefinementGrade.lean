import Langlands.Covering.KazhdanPatterson.KPMinimalScalarJacquet
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionBlockScalar
import Langlands.Covering.KazhdanPatterson.RefinedCoverFirstAdjunction
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.KPSocleAdjacentOrder

/-! # Irreducibility of a refinement at the least Jacquet scalar -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- On each fine block of the selected coarse block, the scalar power at `a`
acts by a complex scalar of modulus `b`. -/
def HasKPUniformRefinementBlockScalar {r : ℕ} (C : BlockShape r)
    (T : BlockRefinement C) (Dr : LocalSplitData (projection (𝒢 r)))
    (mFine : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (C.flatten T) (fun j => K ((C.flatten T).size j)) H c)
      (𝒢 r) (MonoidHom.id _) ((C.flatten T).leviEmbedding F))
    (A : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) Dr.topology ε (C.flatten T))
    (i : Fin C.length) (a : Fˣ) (b : ℝ) : Prop :=
  letI := Dr.topology
  ∃ z : Fin (T i).length → ℂ, (∀ j, ‖z j‖ = b) ∧
    ∀ (j : Fin (T i).length) (v : A.obj),
      A.obj.representation (coveredLeviBlockScalarPower (C.flatten T) (𝒢 r)
        (fun k => K ((C.flatten T).size k)) H c mFine n (C.flattenBlockEquiv T ⟨i, j⟩) a) v =
        z j • v

set_option maxHeartbeats 2000000 in
private theorem isIrreducible_of_minimalScalarJacquetSubquotient_shape
    (hmd : ∀ (s : ℕ) (B : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun k => K (B.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) {I : Finset (Fin (r - 1))} {C : BlockShape r}
    (hC : kpRootShape r I = C) (hlen : C.length = 2)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun j => K (C.size j)) H c)
      (𝒢 r) (MonoidHom.id _) (C.leviEmbedding F))
    (P : KPFamilyRep K H c ε D r) (hP : letI := (D r).topology; P.obj.IsIrreducible)
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P (least + rest))
    {i : Fin C.length} {d : ℕ} {a : Fˣ} {b : ℝ}
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA (C.size i) d a b least rest)
    (W : letI := (D r).topology; SmoothRep.{0, u, u} ℂ (leviPreimage C (𝒢 r)))
    [Nontrivial W]
    (hW : letI := (D r).topology
      (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) I hC) W).IsSubquotient
        ((kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r)) P.obj)))
    (γ : ℂ) (hγ : ‖γ‖ = b ^ least.card)
    (hscalar : letI := (D r).topology
      ∀ v : W, W.representation
        (coveredLeviBlockScalarPower C (𝒢 r) (fun j => K (C.size j)) H c m n i a) v = γ • v) :
    letI := (D r).topology
    W.IsIrreducible := by
  subst C
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let e := kpShapeLeviEquiv (𝒢 r) (D r) I rfl
  let : Nontrivial (SmoothRep.pullback e W) := inferInstanceAs (Nontrivial W)
  have hirr := isIrreducible_of_minimalScalarJacquetSubquotient hn K H c D ε hA hmd hcalc
    hr hlen m P hP hU hcut (SmoothRep.pullback e W) hW γ hγ hscalar
  exact (smoothPullback_isIrreducible_iff e W).mp hirr

set_option maxHeartbeats 2500000 in
/-- A relative induction occurring in a two-block Jacquet module is irreducible if its
chosen coarse block is refined into one scalar of least modulus per least-support entry. -/
theorem isIrreducible_refinedCoveredInduction_of_minimalScalarJacquet
    (hmd : ∀ (s : ℕ) (B : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun k => K (B.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) {I : Finset (Fin (r - 1))} {C : BlockShape r}
    (hC : kpRootShape r I = C) (hlen : C.length = 2) (T : BlockRefinement C)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun j => K (C.size j)) H c)
      (𝒢 r) (MonoidHom.id _) (C.leviEmbedding F))
    (mFine : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (C.flatten T) (fun j => K ((C.flatten T).size j)) H c)
      (𝒢 r) (MonoidHom.id _) ((C.flatten T).leviEmbedding F))
    (P : KPFamilyRep K H c ε D r) (hP : letI := (D r).topology; P.obj.IsIrreducible)
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P (least + rest))
    {i : Fin C.length} {d : ℕ} {a : Fˣ} {b : ℝ}
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA (C.size i) d a b least rest)
    (hcount : (T i).length = least.card)
    (A : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (C.flatten T))
    [Nontrivial A.obj]
    (hFine : HasKPUniformRefinementBlockScalar K H c ε C T (D r) mFine A i a b)
    (hW : letI := (D r).topology
      (SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) I hC)
        ((refinedCoveredInductionFunctor.{u, u} C T (𝒢 r) (D r) hn).obj A.obj)).IsSubquotient
        ((kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpWholeLeviEquiv (𝒢 r) (D r)) P.obj))) :
    letI := (D r).topology
    ((refinedCoveredInductionFunctor.{u, u} C T (𝒢 r) (D r) hn).obj A.obj).IsIrreducible := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let W := (refinedCoveredInductionFunctor.{u, u} C T (𝒢 r) (D r) hn).obj A.obj
  let J := BlockShape.leviRootSubsetEquiv r (C.flatten T)
  have hJI : J ⊆ I := by
    have hroots : BlockShape.leviRootSubsetEquiv r C = I :=
      (congrArg (BlockShape.leviRootSubsetEquiv r) hC).symm.trans
        (leviRootSubsetEquiv_kpRootShape r I)
    rw [← hroots]
    exact leviRootSubsetEquiv_flatten_subset C T
  have hJ : kpRootShape r J = C.flatten T := kpRootShape_leviRootSubsetEquiv r _
  let A' := SmoothRep.pullback (kpShapeLeviEquiv (𝒢 r) (D r) J hJ) A.obj
  let : Nontrivial A' := inferInstanceAs (Nontrivial A.obj)
  let := nontrivial_kpLeviInduction_of_rank hn (𝒢 r) (D r) hJI A'
  let eW := refinedCoveredInductionKPLeviIso (𝒢 r) (D r) hn C T hJI hJ hC A.obj
  let : Nontrivial W :=
    (SmoothRep.equivOfIso eW.symm).injective.nontrivial
  obtain ⟨z, hmod, hz⟩ := hFine
  obtain ⟨γ, hγ, hscalar⟩ := refinedCoveredInduction_blockScalarPower_action
    C T (𝒢 r) K H c mFine (D r) hn ε m A i a z hz
  have hγ' : ‖γ‖ = b ^ least.card := by
    rw [hγ]
    simp [hmod, hcount]
  exact isIrreducible_of_minimalScalarJacquetSubquotient_shape hn K H c D ε hA
    hmd hcalc hr hC hlen m P hP hU hcut W hW γ hγ' hscalar

end Langlands.KazhdanPatterson
