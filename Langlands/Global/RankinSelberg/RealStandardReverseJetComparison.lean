import Langlands.Global.RankinSelberg.RealStandardClosedReverseReduction
import Langlands.Global.RankinSelberg.RealStandardJetShift
import Langlands.Representation.Archimedean.RealSmoothReciprocalQuotient
import Langlands.Representation.Archimedean.RealStandardFiniteLength

/-! # A closed reverse operator from comparison on the proper constituents -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

open DerivativeSmoothVectors RealAffineBlockCrossing RealStandardFiniteLength
open Langlands.Analysis.CoefficientJetMaps HigherJetClosedRange

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

variable {r : ℕ}

local notation "N" => r + 1
local notation "I" => matrixModel ℝ N
local notation:max "BAct" b:max => RealStandardCompactBanach.representation (n := N) b
local notation:max "D" b:max => DerivativeSmoothVectors I (BAct b)
local notation:max "V" b:max => Automorphic.realStandardKFinite N b
local notation:max "Smooth" π:max => DerivativeSmoothVectors I π

/-- Smooth comparison on irreducible subquotients realized in proper stable
subspaces of a specified standard module. -/
def RealStandardProperSubquotientsCompare (r : ℕ) (ds : List RealBlock) : Prop :=
  ∀ (J : Type) [AddCommGroup J] [Module ℂ J]
    (η : Representation ℂ (Matrix.unitaryGroup (Fin (r + 1)) ℝ) J)
    (θ : (ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ J),
    IsRealGKModule (r + 1) η θ → IsAdmissibleGKModule η → IsIrreducibleGKModule η θ →
    (∃ (W : Submodule ℂ (Automorphic.realStandardKFinite (r + 1) ds))
      (hW : IsGKSubmodule (realStandardRep (r + 1) ds) (realStandardLie (r + 1) ds) W) (q : W →ₗ[ℂ] J),
      W ≠ ⊤ ∧ IsGKSubquotientMap η θ hW q) → RealSmoothComparison.{0, 0, 0} η θ

private def HasClosedMap (ds es : List RealBlock) : Prop :=
  ∃ (A : V ds →ₗ[ℂ] V es) (T : D ds →L[ℂ] D es),
    A ≠ 0 ∧ IsRealStandardIntertwiner N (realStandardRep N es) (realStandardLie N es) ds A ∧
      IsClosed (Set.range T) ∧ ∀ f, T (ofCompactFinite ds f) = ofCompactFinite es (A f)

set_option maxHeartbeats 2500000 in
private theorem closed_map_of_comparison {bs cs : List (RealBlock × ℂ)} (w : BlockWord N bs cs)
    (hBase : RealStandardProperSubquotientsCompare r (bs.map Prod.fst)) :
    HasClosedMap (r := r) (bs.map Prod.fst) (cs.map Prod.fst) := by
  obtain ⟨u, v, k, A₀, C, H, hA₀, hI, hC₀, hJets⟩ := realReciprocalStandardJets (r := r) w
  obtain ⟨e, e', he, he', hF, _, hHC, hCH, hClosed⟩ := hJets (k + 1)
  let ds := bs.map Prod.fst
  let es := cs.map Prod.fst
  let T := smoothCoefficientJetMap e e' C
  let sR := smoothJetShift e 1
  let sS := smoothJetShift e' 1
  let p := leadingJetProjection e
  let p' := leadingJetProjection e'
  let U := A₀.ker
  obtain ⟨hlt, hgt⟩ := realStandardFiniteLength N ds w.source_rank
  have ⟨hKer₁, hKer₂⟩ := reciprocalSmoothJet_kernel_inclusions e e' C H (le_refl k) hHC hCH
  have hSum : IsClosed (↑(T.toLinearMap.range ⊔ sS.toLinearMap.range) : Set (Smooth (v.representation (k + 1)))) := by
    apply realSmoothReciprocalQuotient (n := N) (R := u.representation (k + 1)) (S := v.representation (k + 1))
      (A := BAct ds) (ρ := realStandardRep N ds) (π := realStandardLie N ds)
      (u.isContinuous _) (v.isContinuous _) (isContinuousRepresentation ds) (realStandardAdmissible N ds) hlt hgt
      (compactFiniteEquiv ds) (isSmoothGKIntertwiner_compactFiniteEquiv ds)
      T sR sS p hF (realStandardJetShift e' he' 1) (leadingJetProjection_map_group e he)
      (hClosed (Nat.le_succ k)) (isNilpotent_smoothJetShift e') (smoothJetShift_comp_smoothCoefficientJetMap e e' C 1)
      (range_smoothJetShift_one_eq_ker_leading e).symm hKer₁ hKer₂ U
    · intro x y f hxy hf
      have hy : p' (sS y) = 0 := by
        have hys : sS y ∈ sS.toLinearMap.range := sS.toLinearMap.mem_range_self y
        exact LinearMap.mem_ker.mp ((range_smoothJetShift_one_eq_ker_leading e') ▸ hys)
      have hp : p' (T x) = C 0 (p x) :=
        DFunLike.congr_fun (leadingJetProjection_comp_smoothCoefficientJetMap e e' C) x
      have hz : C 0 (p x) = 0 := hp.symm.trans ((congrArg p' hxy).trans hy)
      change ofCompactFinite ds f = p x at hf
      rw [← hf, hC₀] at hz
      have h0 : (compactFiniteEquiv es (A₀ f) : D es) = (compactFiniteEquiv es (0 : V es) : D es) := by
        change ofCompactFinite es (A₀ f) = ofCompactFinite es 0
        rw [hz, map_zero]
      exact (compactFiniteEquiv es).injective (Subtype.ext h0)
    · intro J _ _ η θ hJ haJ hiJ ⟨W, hW, q, hWU, hq⟩
      have hU₀ : U ≠ ⊤ := fun h => hA₀ (LinearMap.ker_eq_top.mp h)
      have hW₀ : W ≠ ⊤ := fun h => hU₀ (top_le_iff.mp (h ▸ hWU))
      exact hBase J η θ hJ haJ hiJ ⟨W, hW, q, hW₀, hq⟩
  have hLeading : IsClosed (Set.range (C 0)) := (realStandardJetLeading e e' C).mpr (by
    rw [← range_smoothJetShift_one_eq_ker_leading e']
    exact hSum)
  exact ⟨A₀, C 0, hA₀, hI, hLeading, hC₀⟩

/-- A closed normalized reverse operator for an ordered standard follows from
smooth comparison on the proper irreducible subquotients of its source. -/
def RealStandardReverseJetComparisonStatement : Prop :=
  ∀ (r : ℕ) (ds : List RealBlock), realRank ds = r + 1 →
    RealStandardProperSubquotientsCompare r ds → RealStandardClosedReverseFor r ds

theorem realStandardReverseJetComparison : RealStandardReverseJetComparisonStatement := by
  intro r ds hd hBase
  obtain ⟨w⟩ := nonempty_reverse_word ds hd
  have hBase' : RealStandardProperSubquotientsCompare r ((markFrom 0 ds).map Prod.fst) := by
    rwa [map_fst_markFrom]
  have h := closed_map_of_comparison w hBase'
  rw [List.map_reverse, map_fst_markFrom] at h
  exact h

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
