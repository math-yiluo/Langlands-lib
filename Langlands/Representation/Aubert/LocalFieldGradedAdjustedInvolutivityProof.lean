import Langlands.Representation.Aubert.LocalFieldGradedAdjustedInvolutivityStatement
import Langlands.Representation.Aubert.LocalFieldSupportSignLawsProof
import Langlands.Representation.Aubert.General.LocalFieldMatrixQuasicuspidalCutClassProof
import Langlands.Representation.Aubert.General.LocalFieldMatrixInvolutivityProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorProof

/-! The Aubert alternating sum and the support sign commute in every rank. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open scoped Classical

namespace Langlands.Aubert.LocalFieldGraded

open GeneralLinear SmoothRep
open General.RationalPointFamily.GL
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open SmoothRep.FiniteLengthGrothendieckGroup

universe u v

section Homogeneous

variable {K : LocalFieldPackage.{u}} (T : K.TopologicalData)

private theorem sign_cut_of_irreducible {n : ℕ} (hn : 0 < n) (C : BlockShape n)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n) :
    letI := T.topology
    ∀ (A : SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear n K.Carrier)) (hA : A.IsIrreducible),
      let x := ofRepresentation A (hasFiniteLength_of_isIrreducible hA)
      let i := map (T.normalizedParabolicInductionFunctor C) (h C).1 (h C).2.1
      let r := map (T.normalizedJacquetFunctor C) (h C).2.2.1 (h C).2.2.2
      adjustOperator.{u, max (u + 1) v} T n LinearMap.id (i (r x)) =
        supportSign.{u, max (u + 1) v} T n
          (SmoothRep.irreducibleIsoClass A hA) • i (r x) := by
  let := T.topology
  intro A hA x i r
  obtain ⟨k, ρ, hemb⟩ := AllFieldBZ.glSupercuspidalEmbedding.{max (u + 1) v, u} K T n hn A hA
  let s : Multiset (CuspidalDatum.{max (u + 1) v, u} T) := List.ofFn ρ
  have hs : IsSupercuspidalSupport A s :=
    ⟨k, ρ, rfl, hemb.isCuspidalConstituent⟩
  obtain ⟨hsum, V, hV, _, hSub⟩ := hemb.isCuspidalConstituent
  let B := T.cuspidalShape ρ hsum
  let σ := FiniteTensor.externalSmoothObject fun j => (V j).obj
  obtain ⟨hσ, hqc⟩ := AllFieldBZ.CuspidalSupport.glCuspidalTensor.{max (u + 1) v, u}
    K T n hn B V
  have hsupport :=
    localFieldMatrixQuasicuspidalCutConstituentSupport.{u, v}
      T hn B C σ (hasFiniteLength_of_isIrreducible hσ) hqc.2 A hSub
  let J := (T.normalizedJacquetFunctor C).obj A
  let P := (T.normalizedParabolicInductionFunctor C).obj J
  have hJ : J.HasFiniteLength := (h C).2.2.1 A (hasFiniteLength_of_isIrreducible hA)
  have hP : P.HasFiniteLength := (h C).1 J hJ
  have hClass : i (r x) = ofRepresentation P hP := by
    simp only [i, r, x, map_ofRepresentation, P, J]
  rw [hClass, supportSign_of_support.{u, max (u + 1) v} T A hA s hs]
  apply sign_of_constituents.{u, max (u + 1) v} T P hP ((-1 : ℤ) ^ (n - s.card))
  intro Q hQ hsub
  exact supportSign_of_support.{u, max (u + 1) v} T Q hQ s
    ⟨k, ρ, rfl, hsum, V, hV, hQ, hsupport Q hQ hsub⟩

/-- Each rankwise alternating operator commutes with its support sign. -/
theorem localFieldMatrixAlternatingOperator_commutes_sign (n : ℕ)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n) :
    letI := T.topology
    let D := localFieldMatrixAlternatingOperator.{u, v} T n h
    let S := adjustOperator.{u, max (u + 1) v} T n LinearMap.id
    S.comp D = D.comp S := by
  let := T.topology
  intro D S
  by_cases hn : n = 0
  · subst n
    have hD : D = LinearMap.id := localFieldMatrixAlternatingOperator_rankZero.{u, v} T h
    rw [hD]
    apply LinearMap.ext
    intro x
    rfl
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    apply ext_irreducible.{u, max (u + 1) v} T
    intro A hA
    let hL := hasFiniteLength_of_isIrreducible hA
    let x := finiteLengthClass.{max (u + 1) v, u} n K.Carrier A hL
    let s := supportSign.{u, max (u + 1) v} T n (SmoothRep.irreducibleIsoClass A hA)
    have hS : S x = s • x := by
      simpa only [LinearMap.id_apply] using
        adjustOperator_irreducible.{u, max (u + 1) v} T n LinearMap.id A hA hL
    change S (D x) = D (S x)
    rw [hS, map_zsmul]
    let : Fintype (BlockShape n) := Fintype.ofFinite _
    simp only [D, localFieldMatrixAlternatingOperator, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, map_sum, map_zsmul, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro C _
    let i := map (T.normalizedParabolicInductionFunctor C) (h C).1 (h C).2.1
    let r := map (T.normalizedJacquetFunctor C) (h C).2.2.1 (h C).2.2.2
    let y := i (r x)
    let z : ℤ := (-1) ^ (n - C.length)
    have hSy : S y = s • y := sign_cut_of_irreducible.{u, v} T hn' C h A hA
    change z • S y = s • (z • y)
    rw [hSy, smul_comm z s y]

end Homogeneous

variable {F : Type u} [Field F] (T : LocalFieldData F)

private theorem adjustedOperator_square (n : ℕ)
    (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hD : letI := T.topology
      let D := localFieldMatrixAlternatingOperator.{u, v} T n h
      D.comp D = LinearMap.id) :
    letI := T.topology
    let A := adjustOperator.{u, max (u + 1) v} (K := LocalFieldPackage.ofField F) T n
      (localFieldMatrixAlternatingOperator.{u, v} T n h)
    A.comp A = LinearMap.id := by
  let := T.topology
  intro A
  let K := LocalFieldPackage.ofField F
  let D := localFieldMatrixAlternatingOperator.{u, v} T n h
  let S := adjustOperator.{u, max (u + 1) v} (K := K) T n LinearMap.id
  have hA : A = D.comp S := adjust_comp.{u, max (u + 1) v} (K := K) T n D
  have hDS : S.comp D = D.comp S :=
    localFieldMatrixAlternatingOperator_commutes_sign.{u, v} (K := K) T n h
  have hSS : S.comp S = LinearMap.id := sign_square.{u, max (u + 1) v} (K := K) T n
  change D.comp D = LinearMap.id at hD
  rw [hA]
  apply LinearMap.ext
  intro x
  change D (S (D (S x))) = x
  rw [show S (D (S x)) = D (S (S x)) from LinearMap.congr_fun hDS (S x),
    show S (S x) = x from LinearMap.congr_fun hSS x]
  exact LinearMap.congr_fun hD x

/-- The actual graded support-adjusted Aubert operator is an involution. -/
theorem localFieldGradedAdjustedInvolutivity :
    LocalFieldGradedAdjustedInvolutivityStatement.{u, v} := by
  intro F _ T
  let := T.topology
  let K := LocalFieldPackage.ofField F
  let h n := (localFieldMatrixInvolutivity.{u, v} F T n).choose
  refine ⟨h, ?_⟩
  intro d
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  let inc := inclusion.{u, max (u + 1) v} (K := K) T n
  change gradedAdjustedOperator.{u, v} T h
    (gradedAdjustedOperator.{u, v} T h (inclusion.{u, max (u + 1) v} (K := K) T n x)) = inc x
  rw [gradedAdjustedOperator_homogeneous.{u, v}, gradedAdjustedOperator_homogeneous.{u, v}]
  exact congrArg inc
    (LinearMap.congr_fun (adjustedOperator_square.{u, v} T n (h n)
      (localFieldMatrixInvolutivity.{u, v} F T n).choose_spec) x)

end Langlands.Aubert.LocalFieldGraded
