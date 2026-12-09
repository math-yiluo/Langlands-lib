import Langlands.Covering.KazhdanPatterson.KPIdentityRefinementGeometricPiece
import Langlands.Covering.KazhdanPatterson.KPMinimalRefinementGrade
import Langlands.Covering.KazhdanPatterson.KPMultisegmentJacquetWords
import Langlands.Covering.KazhdanPatterson.KPRefinedInductionBlockIrreducibility
import Langlands.Covering.KazhdanPatterson.KPRefinedPowerCentralFlatten

/-! # Block irreducibility from a minimal identity Jacquet piece -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Geometric
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

section OneCover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

private def castLeviSmoothRepIso {Q R : BlockShape r} (h : Q = R)
    {X : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage Q σ)}
    {Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage R σ)}
    (e : letI := D.topology; X ≅ (h.symm ▸ Y)) :
    letI := D.topology
    (h ▸ X) ≅ Y := by
  subst R
  exact e

/-- An isomorphism from the source fine Jacquet module to a model for the
common Levi induces an isomorphism on the identity piece. -/
def kpIdentityRefinementGeometricPieceIso
    (B C : BlockShape r) (S : BlockRefinement B) (T : BlockRefinement C)
    (h : B.flatten S = C.flatten T)
    (ρ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ))
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage (C.flatten T) σ))
    (e : letI := D.topology;
      (refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn).obj ρ ≅ (h.symm ▸ A)) :
    letI := D.topology
    kpIdentityRefinementGeometricPiece σ D hn B C S T h ρ ≅
      (refinedCoveredInductionFunctor.{u, u} C T σ D hn).obj A :=
  letI := D.topology
  (refinedCoveredInductionFunctor.{u, u} C T σ D hn).mapIso (castLeviSmoothRepIso σ D h e)

end OneCover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 1500000 in
/-- Under a scalar cut in the target Jacquet module of an irreducible induced
representation, a common-refinement identity piece with the least scalar
modulus gives irreducibility of each block induction of its fine factors. -/
theorem isIrreducible_blockInduction_of_identityRefinement
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) (B C : BlockShape r) (hlen : C.length = 2)
    (S : BlockRefinement B) (T : BlockRefinement C) (h : B.flatten S = C.flatten T)
    (hI : BlockShape.leviRootSubsetEquiv r (B.flatten S) =
      BlockShape.leviRootSubsetEquiv r B ∩ BlockShape.leviRootSubsetEquiv r C)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (P : KPFamilyRep K H c ε D r) (hP : letI := (D r).topology; P.obj.IsIrreducible)
    (eP : letI := (D r).topology; ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ).obj ≅ P.obj)
    {least rest : Multiset (KPWeakClass hn K H c D ε)}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P (least + rest))
    {i : Fin C.length} {d : ℕ} {a : Fˣ} {b : ℝ}
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA (C.size i) d a b least rest)
    (hcount : (T i).length = least.card)
    (mFine : KPShapeComparison (K := K) (H := H) (c := c) (C.flatten T))
    (hmFine : ∀ g, mFine.cochain g = 1) (hFinePos : 0 < (C.flatten T).length)
    (A : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (C.flatten T))
    (eA : letI := (D r).topology;
      (refinedCoveredFineJacquetFunctor.{u, u} B S (𝒢 r) (D r) hn).obj τ.obj ≅ (h.symm ▸ A.obj))
    (β : ∀ k : Fin (C.flatten T).length, KPFamilyRep K H c ε D ((C.flatten T).size k))
    (hβ : ∀ k, letI := (D ((C.flatten T).size k)).topology; (β k).obj.IsIrreducible)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (hAmtp : IsGenuineMetaplecticTensorProduct (C.flatten T) n (𝒢 r) hn (D r) ε
      (fun k => K ((C.flatten T).size k)) H c mFine hA (fun k => D ((C.flatten T).size k))
      hFinePos β ω A)
    (hFine : HasKPUniformRefinementBlockScalar K H c ε C T (D r) mFine A i a b)
    (mBlock : ∀ j, KPShapeComparison (K := K) (H := H) (c := c) (T j))
    (hmBlock : ∀ j g, (mBlock j).cochain g = 1) (hBlockPos : ∀ j, 0 < (T j).length)
    (τT : ∀ j, KPGenuineLeviSmoothRep.{u, u} (𝒢 (C.size j)) (D (C.size j)).topology ε (T j))
    (ωT : ∀ j, Subgroup.center (𝒢 (C.size j)).Extension →* ℂˣ)
    (hτT : ∀ j, IsGenuineMetaplecticTensorProduct (T j) n (𝒢 (C.size j)) hn (D (C.size j)) ε
      (fun k => K ((T j).size k)) H c (mBlock j) hA (fun k => D ((T j).size k))
      (hBlockPos j) (nestedRankRep C T K H c ε D β j) (ωT j) (τT j)) :
    HasIrreducibleNormalizedBlockInductions C T K H c hn D ε τT := by
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let hCpos : 0 < C.length := by omega
  let J := BlockShape.leviRootSubsetEquiv r C
  let hC := kpRootShape_leviRootSubsetEquiv r C
  obtain ⟨m, hm⟩ := hcalc.mapData r hr C
  have hsq := kpIdentityRefinementGeometricPiece_isSubquotient (𝒢 r) (D r) hn ε B C S T h hI τ
  let ei := kpIdentityRefinementGeometricPieceIso (𝒢 r) (D r) hn B C S T h τ.obj A.obj eA
  let eL := kpShapeLeviEquiv (𝒢 r) (D r) J hC
  let eW := (SmoothRep.pullbackFunctor eL).mapIso ei
  let eJ := (kpLeviJacquet.{u, u} (𝒢 r) (D r) hn (Finset.subset_univ J)).mapIso
    ((SmoothRep.pullbackFunctor (kpWholeLeviEquiv (𝒢 r) (D r))).mapIso eP)
  let : Nontrivial A.obj := CuspidalSupportReduction.nontrivial_of_isIrreducible hAmtp.1
  have hR := isIrreducible_refinedCoveredInduction_of_minimalScalarJacquet hn K H c D ε hA
    (fun s Q hs => hcalc.mapData s hs Q) hcalc hr hC hlen T m mFine P hP hU hcut hcount A hFine
    ((SmoothRep.IsSubquotient.of_iso_left eW hsq).of_iso_right eJ)
  have hcompat := refinedPowerCentralCompatible_of_flatten C T K H c m hCpos hn ε D
    mBlock mFine hBlockPos hFinePos hm hmBlock hmFine τT β hr hcalc.torus hcalc.skew hcalc.radical
    ωT hτT hβ ω A hAmtp
  exact isIrreducible_blockInduction_of_refinedInduction C T K H c hn D ε m hCpos
    mBlock mFine hBlockPos hFinePos hm hmBlock hmFine τT β hr hcalc.torus hcalc.skew hcalc.radical
    ωT hτT hβ ω A hAmtp hcompat hR

end Family

end Langlands.KazhdanPatterson
