import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPReversedProductProof
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixDiagonal
import Langlands.Covering.KazhdanPatterson.KPTripleSupportDisjointLast
import Langlands.Representation.Classification.ExactImageEndpoints

/-! # Irreducible heads of two-factor products with disjoint support -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option hygiene false in
local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0

set_option hygiene false in
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

/-- With pairwise disjoint weak cuspidal supports and products in both orders at a
common central character, any irreducible quotient of the specified product is
its irreducible head. -/
def KPDisjointPairProductHeadFor : Prop :=
  ∀ {N a b : ℕ} {ha : 0 < a} {hb : 0 < b} {h : a + b = N} {h' : b + a = N}
    {X : 𝓡 a} {Y : 𝓡 b} {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P Q W : 𝓡 N},
    IsKPPairProduct (hn := hn) (hA := hA)
      (K := K₀) (H := H) (c := c) (D := D) (ε := ε) hb ha h' Y X ω P →
    IsKPPairProduct (hn := hn) (hA := hA)
      (K := K₀) (H := H) (c := c) (D := D) (ε := ε) ha hb h X Y ω Q →
    (letI := (D a).topology; X.obj.IsIrreducible) →
    (letI := (D b).topology; Y.obj.IsIrreducible) →
    KPDisjointWeakCuspidalSupports (hn := hn) (hA := hA)
      (K := K₀) (H := H) (c := c) (D := D) (ε := ε) X Y →
    (letI := (D N).topology; W.obj.IsIrreducible) →
    (letI := (D N).topology; W.obj.IsQuotient P.obj) →
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation W.obj.representation

include hH hψ in
set_option maxHeartbeats 1300000 in
/-- The Jacquet support criterion gives the disjoint-support head property for
the parameter-`c` Hilbert-pairing family. -/
theorem kpDisjointPairProductHeadFor
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε) :
    KPDisjointPairProductHeadFor H hn hA c hc ψ D ε := by
  intro N a b ha hb h h' X Y ω P Q W hP hQ hX hY hdisj hW hWP
  let B := BlockShape.ofPair a b ha hb h
  let π := blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y
  have hi := blockPairFamily_isIrreducible
    (K := K₀) (H := H) (c := c) (D := D) (ε := ε) ha hb h X Y hX hY
  have hd : KPWeakCuspidalSupportsDisjoint (hn := hn) (hA := hA)
      (K := K₀) (H := H) (c := c) (D := D) (ε := ε) B π := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hij rfl).elim
  have hP' := hP.of_shape_eq (BlockShape.ofPair_reverse a b ha hb h h').symm Nat.zero_lt_two
    (blockPairFamily_rev_heq (T := fun s => 𝓡 s) ha hb h h' X Y)
  obtain ⟨m, τ, hτ, _⟩ := hQ
  obtain ⟨m', τ', hτ', ⟨eP⟩⟩ := hP'
  let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
  obtain ⟨e⟩ := (kpReversedProduct F n hζ hn hA H hH c hc ψ hψ D ε
    N B Nat.zero_lt_two π hi m m' ω τ τ' hτ hτ').2
  let eOpp := (ObjectProperty.ι _).mapIso (eP.symm ≪≫ e)
  have hmult := (hcrit.multiplicityOne_of_disjoint Nat.zero_lt_two hi hd m ω τ hτ).2
  obtain ⟨S, _, _, hS, hSmult⟩ :=
    kpOppositeNormalizedInduction_cosocle_of_jacquetMultiplicityOne
      (𝒢 N) (D N) hn ε B τ hτ.1 hmult
  obtain ⟨q, hq⟩ := hWP.trans_iso eOpp
  have hhead := Classification.isIrreducibleHead_of_multiplicity hW q hq hSmult
    (fun V hV p hp => hS V hV ⟨p, hp⟩)
  exact hhead.of_equiv (SmoothRep.equivOfIso eOpp.symm)

end Langlands.KazhdanPatterson
