import Langlands.Representation.TensorProduct.MultiplicityCancellation
import Langlands.Shimura.PEL.HarrisPacketSummandCompactTypeComparison

/-! # The root weight of a Harris middle-degree cochain vector -/

noncomputable section

open Algebra NumberField Module
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura

open Langlands.Archimedean
open private offBlockIndices card_positive_tangentWeights
  from Langlands.Shimura.Unitary.HarrisUnitaryTangentWeights

variable {n : ℕ}

/-- Sum, in the standard weight coordinates, of the off-block noncompact roots
`e_a - e_b` whose values `c a - c b` on the diagonal grading `c` are strictly
positive. When the entries of `c` are pairwise distinct, this is the sum of
the positive noncompact roots of the chamber containing `c`; for a singular
`c` it can be smaller, for example zero when `c` is constant. -/
def harrisUnitaryPositiveNoncompactRootSum (hn : 1 < n) (c : Fin n → ℤ) (j : Fin n) : ℤ :=
  ∑ r ∈ positiveWeightIndices (harrisUnitaryTangentWeight hn c),
    ((if j = (offBlockIndices hn r).1 then 1 else 0) -
      (if j = (offBlockIndices hn r).2 then 1 else 0))

theorem harrisUnitaryPositiveNoncompactRootSum_eval (hn : 1 < n) (c c' : Fin n → ℤ) :
    (∑ j, harrisUnitaryPositiveNoncompactRootSum hn c j * c' j) =
      ∑ r ∈ positiveWeightIndices (harrisUnitaryTangentWeight hn c), harrisUnitaryTangentWeight hn c' r := by
  simp only [harrisUnitaryPositiveNoncompactRootSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
  simp [harrisUnitaryTangentWeight]

end Langlands.Shimura

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean
open private card_positive_tangentWeights
  from Langlands.Shimura.Unitary.HarrisUnitaryTangentWeights
open private harrisPacketSummandCochainSourceCircle_apply
  from Langlands.Shimura.PEL.HarrisPacketSummandCochainWeights

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (coeff : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "Q" => harrisUnitaryStabilizerPair n Places d₀
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "T" => HarrisUnitaryLieAlgebra n Places ⧸ LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "ξ" => ℂ ⊗[L] W
local notation "Vd" => Module.Dual ℂ ξ
local notation "B" => Fin (n - 1) ⊕ Fin (n - 1)

local instance harrisPacketSummandCochainRootWeightPlacesFintype : Fintype Places := Fintype.ofFinite Places

private theorem exists_weight_harrisPacketCoefficientDualCircle_of_highestWeight
    {c : Places → Fin n → ℤ} {v : Vd} {weight : Places → Fin n → ℂ}
    (hv : Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
      ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom)
      (fun i j => (c i j : ℝ)) weight v)
    (c' : Places → Fin n → ℤ) :
    ∃ l : ℤ, (∑ i, ∑ j, weight i j * (c' i j : ℂ)) = (l : ℂ) ∧
      v ∈ circleWeightSpace (V := Vd)
        (Representation.dual (k := ℂ) (G := Circle) (V := ξ)
          (harrisPacketCoefficientCircle D C coeff c')) l := by
  let θ : Representation ℂ Circle Vd := Representation.dual (harrisPacketCoefficientCircle D C coeff c')
  let π := (contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom
  let G := π (harrisPacketCoefficientCircleGrading c')
  have hθ : HasCircleDifferential θ G := hasCircleDifferential_harrisPacketCoefficientCircle_dual D C coeff c'
  have hG : G v = (∑ i, ∑ j, weight i j * (c' i j : ℂ)) • v := by
    have he := hv.2.2 (Kostant.productDiagonalGrading (fun i j => (c' i j : ℝ)))
      (fun i j k hjk => Matrix.diagonal_apply_ne _ hjk)
    simp only [Kostant.productDiagonalGrading, Matrix.diagonal_apply_eq, Complex.ofReal_intCast] at he
    exact he
  obtain ⟨l, hl⟩ := hθ.exists_int_of_eigen hv.1 hG
  refine ⟨l, hl, ?_⟩
  change v ∈ circleWeightSpace θ l
  rw [hθ.circleWeightSpace_eq_eigenspace, ← hl]
  exact Module.End.mem_eigenspace_iff.mpr hG

set_option maxHeartbeats 3000000 in
/-- For a grading `c` that is injective at the distinguished place, the wedge
of the positive noncompact root spaces tensored with a vector `v` of the dual
coefficient satisfying the highest weight conditions for `c` is a nonzero
simultaneous diagonal weight vector whose weight is the sum of the two
weights. No irreducibility of the coefficient is assumed, and no extremality
in the cochain source is asserted. -/
theorem exists_harrisPacketSummandCochainVector_of_highestWeight
    {c : Places → Fin n → ℤ} (hc : Function.Injective (c d₀))
    {v : Vd} {weight : Places → Fin n → ℂ}
    (hv : Kostant.IsProductHighestWeightVectorFor (n := fun _ => n)
      ((contragredientLie (D.coefficientLie coeff)).comp (ι).lieHom)
      (fun i j => (c i j : ℝ)) weight v) :
    ∃ x : (⋀[ℂ]^(n - 1) T) ⊗[ℂ] Vd, x ≠ 0 ∧
      ∀ c' : Places → Fin n → ℤ, ∃ k : ℤ,
        (∑ i, ∑ j, (weight i j + if i = d₀ then
          (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) else 0) *
            (c' i j : ℂ)) = (k : ℂ) ∧
        x ∈ circleWeightSpace (V := (⋀[ℂ]^(n - 1) T) ⊗[ℂ] Vd)
          (fun z => harrisPacketSummandCochainSourceCircle D C coeff c' (n - 1) z) k := by
  let e := Fintype.equivFin B
  let _ : LinearOrder B := LinearOrder.lift' e e.injective
  let b := harrisUnitaryTangentBasis d₀ C.rank_gt_one
  let s : Set.powersetCard B (n - 1) :=
    ⟨positiveWeightIndices (harrisUnitaryTangentWeight C.rank_gt_one (c d₀)),
      card_positive_tangentWeights C.rank_gt_one hc⟩
  let x := b.exteriorPower (n - 1) s
  refine ⟨x ⊗ₜ[ℂ] v, TensorMultiplicity.tmul_ne_zero (K := ℂ) ((b.exteriorPower _).ne_zero s) hv.1,
    fun c' => ?_⟩
  have hvc' := exists_weight_harrisPacketCoefficientDualCircle_of_highestWeight
    (L := L) (W := W) D C coeff (c := c) (v := v) (weight := weight) hv c'
  obtain ⟨l, hl, hvc⟩ := hvc'
  let r := ∑ i ∈ s.val, harrisUnitaryTangentWeight C.rank_gt_one (c' d₀) i
  have hxr := exteriorPower_basis_mem_circleWeightSpace b (harrisUnitaryTangentWeight C.rank_gt_one (c' d₀))
    (harrisUnitaryTangentBasis_mem_circleWeightSpace d₀ C.rank_gt_one (c' d₀)) s
  refine ⟨r + l, ?_, ?_⟩
  · have hs : (∑ j, (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) *
        (c' d₀ j : ℂ)) = (r : ℂ) := by
      exact_mod_cast harrisUnitaryPositiveNoncompactRootSum_eval C.rank_gt_one (c d₀) (c' d₀)
    have hadd :
        (∑ i, ∑ j, (if i = d₀ then (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ)
          else 0) * (c' i j : ℂ)) = (r : ℂ) := by
      calc
        _ = ∑ i, if i = d₀ then ∑ j, (harrisUnitaryPositiveNoncompactRootSum C.rank_gt_one (c d₀) j : ℂ) *
          (c' i j : ℂ) else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            by_cases hi : i = d₀
            · simp only [ite_eq_left hi]
            · simp only [ite_eq_right hi, zero_mul, Finset.sum_const_zero]
        _ = _ := by simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hs
    simp only [add_mul, Finset.sum_add_distrib, hl, hadd, Int.cast_add, add_comm]
  · refine mem_circleWeightSpace.mpr (fun z => ?_)
    let α := (Q).tangentExteriorAction (n - 1) (harrisUnitaryCompactCircle d₀ (c' d₀) z)
    let β := Representation.dual (k := ℂ) (G := Circle) (V := ξ)
      (harrisPacketCoefficientCircle D C coeff c') z
    have hx : α x = (z : ℂ) ^ r • x := mem_circleWeightSpace.mp hxr z
    have hy : β v = (z : ℂ) ^ l • v := mem_circleWeightSpace.mp hvc z
    calc
      _ = TensorProduct.map α β (x ⊗ₜ[ℂ] v) :=
        congrArg (fun f => f (x ⊗ₜ[ℂ] v)) (harrisPacketSummandCochainSourceCircle_apply D C coeff c' _ z)
      _ = α x ⊗ₜ[ℂ] β v := TensorProduct.map_tmul _ _ _ _
      _ = ((z : ℂ) ^ (r + l)) • (x ⊗ₜ[ℂ] v) := by
        rw [hx, hy, TensorProduct.smul_tmul_smul, zpow_add₀ (Circle.coe_ne_zero z)]

end Langlands.Shimura.KottwitzReal
