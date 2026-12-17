import Langlands.Covering.KazhdanPatterson.KPCentralPowerDetection

/-! # The difference of the two geometric class sums on a Levi -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open GeneralLinear (BlockShape)
open Global KPLeviClass
open scoped Classical
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n] {B : BlockShape r}
  {hζ : (primitiveRoots n K).Nonempty}
local notation "V" => KTheory.NumberFieldPlace K
local notation "P" => centralPowerIndex B n (Set.univ : Set V)

omit [NumberField K] in
/-- Summing over all block translations of the chosen class introduces the
extra factor of the degree of the cover. Only splitting at that class is used. -/
theorem KPLeviClass.HasSplitMatch.sum_translates {x : B.Levi K} {I : KPLeviClass B K → ℂ}
    {W : ℂ} (h : HasSplitMatch n x I W) (hζ : (primitiveRoots n K).Nonempty) (i : Fin B.length) :
    ∑' u : Fin B.length → rootsOfUnity n K, I (KPLeviClass.mk B (translate B x u)) = n * W := by
  have hcard : Nat.card (rootsOfUnity n K) = n := by
    obtain ⟨ζ,hζ⟩ := hζ
    exact (isPrimitiveRoot_of_mem_primitiveRoots hζ).card_rootsOfUnity
  let := Fintype.ofFinite (rootsOfUnity n K)
  let := Fintype.ofFinite (relativeRoots B i n K)
  rw [← h.relative hζ i, ← (splitRoots B i).tsum_eq, tsum_fintype, Fintype.sum_prod_type,
    tsum_fintype]
  have he (z : rootsOfUnity n K) (u : relativeRoots B i n K) :
      I (KPLeviClass.mk B (translate B x (splitRoots B i (z,u)))) =
        I (KPLeviClass.mk B (translate B x u.val)) := by
    obtain ⟨m,T,hT,_⟩ := h
    rw [hT, hT]
    apply Finset.sum_congr rfl
    intro j _
    rw [← (T j).diagonal hζ (translate B x u.val) z]
    unfold translate
    rw [← mul_assoc, ← map_mul]
    rfl
  simp only [he, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard,
    nsmul_eq_mul]

namespace KPTraceCoverData
variable {C : KPTraceCoverData hζ r c} {S : Set (KTheory.NumberFieldPlace K)} {a b : KPLeviClass B K → ℂ}
local notation "E" => C.datum.cocycle.Extension
local notation "R" => C.rationalLift.comp (B.leviEmbedding K)

namespace CoefficientDescent
variable (D : C.CoefficientDescent B S a b)

/-- Equality of the descended unipotent coefficients below the ambient dimension. -/
def SmallerComparison : Prop :=
  ∀ x, CoefficientSupport B S x → unipotentOrbit B x ≠ {1} →
    Module.finrank K (kpCoefficientAlgebra B x) < r ^ 2 →
    let H := kpLeviCoefficientCentralizer B x
    D.u H (unipotentOrbit B x) = D.v (H.comap (kpNumberFieldAdelicProjection C.datum))
      (unipotentOrbit B x)

private def centralClasses (B : BlockShape r) (n : ℕ) (K : Type) [Field K] [NumberField K] :
    Set (KPLeviClass B K) :=
  {t | ∃ y, CentralResidual B Set.univ y ∧ KPLeviClass.mk B (y ^ n) = t}

/-- Replace the covering coefficient on the central remainder by the ordinary
coefficient of a primary root. -/
private def corrected (n : ℕ) (a b : KPLeviClass B K → ℂ) (t : KPLeviClass B K) : ℂ :=
  if h : t ∈ centralClasses B n K then
    a (KPLeviClass.mk B (centralPowerIndex.rep (⟨t,h⟩ : centralPowerIndex B n (Set.univ : Set V))))
  else b t

include D in
private theorem corrected_primary (x : B.Levi K) (h : corrected n a b (KPLeviClass.mk B x) ≠ 0) :
    KPPrimaryLevi B x := by
  unfold corrected at h
  split at h
  next he =>
    let i : P := ⟨KPLeviClass.mk B x, he⟩
    have hi := i.residual.1
    have hp := (coefficientSupport_pow_iff B Set.univ (NeZero.pos n)
      (hi.primary B Set.univ)).mpr hi
    exact (hp.congr B Set.univ (y := x) i.power).primary B Set.univ
  next => exact (D.support_cover h).primary B S

private theorem corrected_eq (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hind : D.SmallerComparison) (x : B.Levi K) (hx : KPPrimaryLevi B x) :
    a (KPLeviClass.mk B x) = corrected n a b (KPLeviClass.mk B (x ^ n)) := by
  unfold corrected
  split
  next he =>
    let i : P := ⟨KPLeviClass.mk B (x ^ n), he⟩
    exact (D.linear_fiber h1 hx (i.residual.1.primary B Set.univ) i.power).symm
  next he =>
    rw [D.linear, D.cover, coefficientSupport_pow_iff B S (NeZero.pos n) hx]
    split_ifs with hs
    · rw [C.coefficientCentralizer_pow B hr h1 hx, unipotentOrbit_pow B hζ h1 hx]
      by_cases ho : unipotentOrbit B x = {1}
      · rw [ho]
        exact C.coefficientVolumes_eq B hr h1 hx
          (D.volumes x hs ((unipotentOrbit_eq_one_iff B x).mp ho))
      · apply hind x hs ho
        apply kpCoefficientAlgebra_finrank_lt B (by omega) x
        exact fun hc => he ⟨x, ⟨⟨hs.1, fun v hv => (hv (Set.mem_univ _)).elim⟩, ho, hc.2⟩, rfl⟩
    · rfl

/-- Regroup the ordinary class sum by powers. Only the sum of orbital weights
on each block scalar orbit is prescribed, independently of coefficient comparison. -/
private theorem corrected_sum (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hind : D.SmallerComparison) {I : KPLeviClass B K → ℂ} {W : E → ℂ}
    (hW : C.LeviOrbitalWeight B W) (hf : Summable (fun t => a t * I t))
    (hm : ∀ x : B.Levi K, KPPrimaryLevi B x → a (KPLeviClass.mk B x) ≠ 0 →
      ∑' u : Fin B.length → rootsOfUnity n K, I (KPLeviClass.mk B (translate B x u)) =
        n * W ((R) (x ^ n))) :
    HasSum (fun t => (n : ℂ) * (corrected n a b t * C.leviClassValue B W t)) (∑' t, a t * I t) := by
  apply C.hasSum_primaryLevi_of_power B hr h1 _ _ hf.hasSum
  · exact fun x h => (D.support (left_ne_zero_of_mul h)).primary B S
  · intro y h
    have hy := right_ne_zero_of_mul h
    rw [hW.classValue_mk B C y] at hy
    exact ⟨D.corrected_primary y (left_ne_zero_of_mul hy), hW.good B C y (right_ne_zero_of_mul hy)⟩
  · intro x hx
    change ∑' u : Fin B.length → rootsOfUnity n K,
      a (KPLeviClass.mk B (translate B x u)) * I (KPLeviClass.mk B (translate B x u)) = _
    simp only [D.linear_translate h1 hx, tsum_mul_left, hW.classValue_mk B C,
      ← D.corrected_eq hr h1 hind x hx]
    by_cases h : a (KPLeviClass.mk B x) = 0
    · simp [h]
    · rw [hm x hx h, mul_left_comm]

/-- The discrepancy of the full sums is supported on powers of scalar
translates of nonidentity unipotents. The index includes every scalar, even
when the set of places varies. -/
theorem class_difference (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hind : D.SmallerComparison) {I : KPLeviClass B K → ℂ} {W : E → ℂ}
    (hW : C.LeviOrbitalWeight B W) (hf : Summable (fun t => a t * I t))
    (hg : Summable (fun t => b t * C.leviClassValue B W t))
    (hm : ∀ x : B.Levi K, KPPrimaryLevi B x → a (KPLeviClass.mk B x) ≠ 0 →
      ∑' u : Fin B.length → rootsOfUnity n K, I (KPLeviClass.mk B (translate B x u)) =
        n * W ((R) (x ^ n))) :
    (n : ℂ) * (∑' t, b t * C.leviClassValue B W t) - (∑' t, a t * I t) =
      n * ∑' i : P, (b i.val - a (KPLeviClass.mk B i.rep)) * W ((R) (i.rep ^ n)) := by
  let d := fun t => (n : ℂ) * (b t * C.leviClassValue B W t) -
    n * (corrected n a b t * C.leviClassValue B W t)
  have hd : Function.support d ⊆ centralClasses B n K := by
    intro t ht
    by_contra h
    exact ht (by simp [d, corrected, h])
  have he := (hg.hasSum.mul_left (n : ℂ)).sub (D.corrected_sum hr h1 hind hW hf hm)
  refine he.tsum_eq.symm.trans ?_
  change ∑' t, d t = _
  rw [← tsum_subtype_eq_of_support_subset hd, ← tsum_mul_left]
  apply tsum_congr
  intro i
  have hi : C.leviClassValue B W i.val = W ((R) (centralPowerIndex.rep i ^ n)) :=
    (congrArg (C.leviClassValue B W) (centralPowerIndex.power i).symm).trans
      (hW.classValue_mk B C _)
  simp only [d, corrected, dite_eq_left i.property, hi, sub_mul, mul_sub]
  rfl

end CoefficientDescent
end KPTraceCoverData
end Langlands.KazhdanPatterson
