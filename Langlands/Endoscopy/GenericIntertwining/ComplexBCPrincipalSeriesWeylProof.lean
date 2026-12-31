import Langlands.Endoscopy.Classical.SplitBCTorusProof
import Langlands.Endoscopy.GenericIntertwining.ComplexDiagonalInduction
import Langlands.Endoscopy.GenericIntertwining.ComplexInductionCharacterComparison
import Langlands.Endoscopy.GenericIntertwining.ComplexSpecialConnected
import Langlands.Endoscopy.GenericIntertwining.ComplexSymplecticConnected
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra

/-! # Weyl conjugacy of the unitary principal series for complex symplectic and odd special orthogonal groups -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC ClassicalForm Langlands.RealReductive MeasureTheory
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open scoped _root_.Matrix

variable {b : Family} {n : ℕ}

private theorem bcLevi_iff_torus (b : Family) (n : ℕ) (g : points b n ℂ) :
    g ∈ (bcBorel b n).pair.leviSubgroup ↔ g ∈ torus b n ℂ := by
  rw [(torusStatement ℂ b n).2.2 g]
  refine ⟨fun hg _ _ h => bcBorel_levi_offDiag b n hg h, fun hg => ?_⟩
  apply ((bcBorel b n).mem_levi_iff_of_scalar (bcBorel_scalar b n) g).mpr
  exact fun x y h => hg x y (fun e => h (congrArg _ e))

private theorem bcOddRange (n : ℕ) : (bcComplex .oddSO n).toUnits.range =
    (bcComplex .oddSO n).hull ⊓ GeneralLinear.determinant.ker :=
  Subgroup.range_subtype (points .oddSO n ℂ)

private theorem bcOddConnected (n : ℕ) :
    (detOneGroup (bcComplex .oddSO n) (bcOddRange n)).IsConnectedRealPoints := by
  refine detOneGroup_connected _ _ (gramUnit .oddSO n ℂ) ?_ ?_
  · rw [coe_gramUnit]
    ext i j
    simp only [Matrix.transpose_apply, gram, Matrix.of_apply, reduceCtorEq, false_and, ite_false]
    simp only [show i = j.rev ↔ j = i.rev by rw [← Fin.rev_inj, Fin.rev_rev, eq_comm]]
  · change bcHull .oddSO n ℂ = UnitaryGroup.ofForm (AlgHom.id ℂ ℂ) (gramUnit .oddSO n ℂ).val
    rw [coe_gramUnit]

private theorem bcSignedProduct {χ χ' : TorusCharacter n} {σ : Equiv.Perm (Fin n)}
    {ε : Fin n → Bool} (h : ∀ i z, χ' i z = if ε i then (χ (σ i) z)⁻¹ else χ (σ i) z)
    (t : Fin n → ℂˣ) : (∏ i, χ i (t i)) = ∏ i, χ' i (signedTorus σ ε t i) := by
  refine (Equiv.prod_comp σ (fun i => χ i (t i))).symm.trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [h]
  cases hε : ε i <;> simp [signedTorus, hε]

section Comparison

variable {R : RealReductiveGroup (Mat b n ℂ) (points b n ℂ)} (P : ParabolicPair R)
  (hL : ∀ g, g ∈ P.leviSubgroup ↔ g ∈ torus b n ℂ)

include hL in
private theorem bcSplitTrivial (hR : R.IsConnectedRealPoints) : R.lieSplitComponent = ⊥ := by
  have hI := connectedRealPointsInnerType _ _ R hR
  refine eq_bot_iff.mpr fun X hX => (Submodule.mem_bot ℝ).mpr ?_
  apply R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hI hX
  have hx : R.exp X ∈ P.leviSubgroup :=
    (P.splitPartExp (P.centralSplitInclusion ⟨X,hX⟩)).property
  obtain ⟨t, ht⟩ := (hL _).mp hx
  change diagonal b t = (R.exp X).val at ht
  obtain ⟨g, hg, he⟩ := exists_semiconj_signed b (Equiv.refl (Fin n)) (fun _ => true)
  have hc := R.splitComponent_commute hI ⟨R.exp X, R.exp_mem_splitComponent hX⟩ ⟨g,hg⟩
  have hinv : (R.exp X)⁻¹ = R.exp X := by
    apply Subtype.ext
    refine mul_left_cancel (show g * (R.exp X).val⁻¹ = g * (R.exp X).val from ?_)
    have he' := he t
    rw [show signedTorus (Equiv.refl _) (fun _ => true) t = t⁻¹ by rfl, map_inv, ht] at he'
    exact he'.trans (congrArg Subtype.val hc)
  intro χ _
  have hsq : R.exp X * R.exp X = 1 :=
    (congrArg (· * R.exp X) hinv.symm).trans (inv_mul_cancel _)
  rw [sq, ← map_mul, hsq, map_one]

include hL in
private theorem bcOffDiag : ∀ g ∈ P.leviSubgroup, ∀ x y : Index b n, x ≠ y →
    (g.val : Mat b n ℂ) x y = 0 :=
  fun g hg => ((torusStatement ℂ b n).2.2 g).mp ((hL g).mp hg)

include hL in
private theorem bcZeroOffDiag : ∀ g ∈ P.zeroLeviSubgroup, ∀ x y : Index b n, x ≠ y →
    (g.val : Mat b n ℂ) x y = 0 :=
  fun g hg => bcOffDiag P hL g hg.1

private theorem bcDiagonalProduct (χ : TorusCharacter n) (x : P.leviSubgroup) (t : Fin n → ℂˣ)
    (ht : diagonal b t = x.val.val) :
    torusProduct χ (row b) (diagonalUnits _ (bcOffDiag P hL) x) = ∏ i, χ i (t i) := by
  change (∏ i, χ i (diagonalUnits _ (bcOffDiag P hL) x (row b i))) = _
  refine Finset.prod_congr rfl fun i _ => congrArg (χ i) (Units.ext ?_)
  rw [diagonalUnits_apply]
  change x.val.val.val (row b i) (row b i) = (t i).val
  rw [← ht]
  change Matrix.diagonal (fun j => (weight b j t : ℂ)) (row b i) (row b i) = _
  rw [Matrix.diagonal_apply_eq, weight_row_eq]

private def bcOnZero (χ : TorusCharacter n) : P.zeroLeviSubgroup →* ℂˣ :=
  (torusProduct χ (row b)).comp (diagonalUnits _ (bcZeroOffDiag P hL))

private theorem bcOnZero_continuous (χ : TorusCharacter n) : Continuous (bcOnZero P hL χ) :=
  (continuous_torusProduct χ (row b)).comp (continuous_diagonalUnits _ _)

private def bcOnSplit (d : Fin n → ComplexCharacterData) : P.ComplexDual :=
  exponentDual P (row b) fun i => 2 * (d i).exponent

private def bcInduced (d : Fin n → ComplexCharacterData) : HilbertRepresentation (points b n ℂ) :=
  P.normalizedInduction
    (HilbertRepresentation.ofCharacter (bcOnZero P hL (dataCharacter d))
      (bcOnZero_continuous P hL _)) (bcOnSplit P d)

variable (hU : R.toUnits = (points b n ℂ).subtype)
  (hD : ∀ X : P.splitPart, Matrix.IsDiag (X : Mat b n ℂ))
  (hi : ∀ (X : P.splitPart) i, ((X : Mat b n ℂ) i i).im = 0)

include hU hD hi in
private theorem bcTerm (d : Fin n → ComplexCharacterData) (x : P.leviSubgroup) (t : Fin n → ℂˣ)
    (ht : diagonal b t = x.val.val) :
    P.inducingCharacterTerm (fun m => (bcOnZero P hL (dataCharacter d) m : ℂ)) (bcOnSplit P d) x =
      (Real.sqrt |P.leviGroup.weylDiscriminant 1| : ℂ) *
        ((∏ i, dataCharacter d i (t i) : ℂˣ) : ℂ) := by
  refine (inducingCharacterTerm_diagonal P (bcOffDiag P hL) (bcZeroOffDiag P hL) hU hD hi
    (row b) d x).trans ?_
  rw [bcDiagonalProduct P hL _ x t ht]

include hU hD hi in
private theorem bcCompare (hR : R.IsConnectedRealPoints) (d d' : Fin n → ComplexCharacterData)
    (hν : ∀ X, (bcOnSplit P d X).re = 0) (hν' : ∀ X, (bcOnSplit P d' X).re = 0)
    (hw : WeylRelated (dataCharacter d) (dataCharacter d')) :
    IsUnitaryEquivalent (bcInduced P hL d) (bcInduced P hL d') := by
  have hc := commute_of_diagonal _ (bcOffDiag P hL)
  let := P.zeroLevi.locallyCompactSpace_zeroGroup
  let μ : Measure P.zeroLevi.zeroGroup := Measure.haar
  have hb (e : Fin n → ComplexCharacterData) := isBasicData_ofCharacter P
    (bcOnZero P hL (dataCharacter e)) (bcOnZero_continuous P hL _) hc (bcOnSplit P e)
  have hΘ (e : Fin n → ComplexCharacterData) := isRegularCharacterFunction_ofCharacter P
    (bcOnZero P hL (dataCharacter e)) (bcOnZero_continuous P hL _) μ
  obtain ⟨σ, ε, hε⟩ := hw
  obtain ⟨g, hg, he⟩ := exists_semiconj_signed b σ ε
  let u : points b n ℂ := ⟨g,hg⟩
  refine isUnitaryEquivalent_of_conj_inducingCharacterTerm P hR (bcSplitTrivial P hL hR) hc
    (hb d) (hb d') hν hν' (hΘ d) (hΘ d') u⁻¹ ?_
  intro x
  obtain ⟨t, ht⟩ := (hL _).mp x.property
  change diagonal b t = x.val.val at ht
  let y : points b n ℂ := ⟨diagonal b (signedTorus σ ε t), (torusStatement ℂ b n).2.1 _⟩
  have hy : y ∈ P.leviSubgroup := (hL y).mpr ⟨signedTorus σ ε t, rfl⟩
  refine ⟨⟨y,hy⟩, ?_, ?_⟩
  · have h : u * y = x.val * u := Subtype.ext ((he t).trans (congrArg (· * g) ht))
    rw [inv_inv, mul_assoc, ← h, inv_mul_cancel_left]
  · rw [bcTerm P hL hU hD hi d x t ht, bcTerm P hL hU hD hi d' _ (signedTorus σ ε t) rfl,
      bcSignedProduct hε t]

end Comparison

/-- Signed permutations preserve the isometry class of the unitary principal series. -/
theorem bcPrincipalSeriesWeyl (b : Family) (n : ℕ) : BCPrincipalSeriesWeylStatement b n := by
  intro d d' hd hw
  have hd' := hd.of_weylRelated hw
  have hD : ∀ X : (bcBorel b n).pair.splitPart, Matrix.IsDiag (X : Mat b n ℂ) :=
    fun X => (bcBorel_scalar b n X.val X.property).1
  cases b with
  | sp =>
    exact bcCompare (bcBorel .sp n).pair (bcLevi_iff_torus .sp n) rfl hD
      (bcBorel_splitPart_im .sp) (sp_isConnectedRealPoints n) d d'
      (bcExponent_re .sp d hd) (bcExponent_re .sp d' hd') hw
  | oddSO =>
    unfold bcPrincipalSeries
    rw [← detOnePair_normalizedInduction (bcComplex .oddSO n) (bcOddRange n),
        ← detOnePair_normalizedInduction (bcComplex .oddSO n) (bcOddRange n)]
    exact bcCompare (detOnePair (bcComplex .oddSO n) (bcOddRange n) (bcBorel .oddSO n).pair)
      (bcLevi_iff_torus .oddSO n) rfl hD (bcBorel_splitPart_im .oddSO) (bcOddConnected n) d d'
      (bcExponent_re .oddSO d hd) (bcExponent_re .oddSO d' hd') hw

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
