import Langlands.Global.Factors.CuspidalInducingDataRigidityStatement
import Langlands.Global.Factors.CuspidalPairPoleStatement
import Langlands.Automorphic.HeckeTwist.OperatorTwist
import Langlands.Global.HeckeNormPower

/-! # Rigidity of normalized cuspidal inducing data and their exponents -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators

universe u uQ

namespace Langlands.Global

open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation PositiveRankCuspidalClass)
open CompletionPadic (padicField)
open Correspondence (AutomorphicObject IsSphericalClass IsSubquotientOf sphericalSubgroup)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents localClass)
open CuspidalPairPoles (IsTrivialOnSplitCentre)

private local instance {F : Type u} [Field F] [NumberField F] (v : FinitePlace F) (n : ℕ) :
    TopologicalSpace (GeneralLinear n (padicField v).Carrier) :=
  (padicField v).canonicalGeneralLinearTopology n

/-- Getz–Hahn Theorem 10.7.2 for split-centre-trivial cuspidal realizations and complex
determinant exponents. The common spherical subquotient is tested on the normalized block
inductions of the local components after twisting. The matching recovers both the exponents
and the original cuspidal classes. -/
def NormalizedCuspidalInducingDataRigidityStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r k k' : ℕ) (m : Fin k → ℕ) (m' : Fin k' → ℕ)
    (hm : ∑ i, (m i + 1) = r + 1) (hm' : ∑ j, (m' j + 1) = r + 1)
    (T : ∀ i, CuspidalOperatorRealization F (m i))
    (T' : ∀ j, CuspidalOperatorRealization F (m' j))
    (z : Fin k → ℂ) (z' : Fin k' → ℂ)
    (P : ∀ i, CuspidalSpectralPresentation.{u, uQ}
      ((T i).heckeDeterminantTwist (HeckeCharacter.normPower F (z i))))
    (P' : ∀ j, CuspidalSpectralPresentation.{u, uQ}
      ((T' j).heckeDeterminantTwist (HeckeCharacter.normPower F (z' j))))
    (h : ∀ i, HasIrreducibleAdmissibleComponents (P i))
    (h' : ∀ j, HasIrreducibleAdmissibleComponents (P' j))
    (S : Finset (FinitePlace F)),
    (∀ i, IsTrivialOnSplitCentre (T i)) →
    (∀ j, IsTrivialOnSplitCentre (T' j)) →
    (∀ v ∉ S,
      (∀ i, IsSphericalClass (padicField v) (localClass (P i) (h i) v)) ∧
      (∀ j, IsSphericalClass (padicField v) (localClass (P' j) (h' j) v)) ∧
      ∃ A : AutomorphicObject.{u, u} (padicField v) r.succPNat,
        fixedVectors A.obj.representation (sphericalSubgroup (padicField v) r) ≠ ⊥ ∧
        IsSubquotientOf
          ((padicField v).canonicalNormalizedProductInduced
            ⟨k, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩
            (fun i => (((P i).localComponent v).padicObject
              (h i v).1 (h i v).2).obj.representation))
          A.obj.representation ∧
        IsSubquotientOf
          ((padicField v).canonicalNormalizedProductInduced
            ⟨k', fun j => m' j + 1, fun _ => Nat.succ_pos _, hm'⟩
            (fun j => (((P' j).localComponent v).padicObject
              (h' j v).1 (h' j v).2).obj.representation))
          A.obj.representation) →
    ∃ e : Fin k ≃ Fin k', ∀ i, z i = z' (e i) ∧
      PositiveRankCuspidalClass.ofFixedRank (T i).isoClass =
        PositiveRankCuspidalClass.ofFixedRank (T' (e i)).isoClass

end Langlands.Global
