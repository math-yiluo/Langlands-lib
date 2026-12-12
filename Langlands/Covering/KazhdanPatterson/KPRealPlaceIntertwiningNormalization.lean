import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningJetContinuation
import Langlands.Global.Factors.HeckeArchimedeanZeta

/-! # Scalar normalization of real local Weyl integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory NumberField Set TopologicalSpace
open Langlands.Analysis Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.HeckeFunctionalEquation
open Langlands.Global.RankinSelbergGlobal.RealIwasawa
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical Manifold Matrix.Norms.Operator

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  {σ : RationalGL K (m + 1) →* D.cocycle.Extension}
  [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension]
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)

local notation "r" => (m + 1)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
local notation "V" => (Fin r → ℂ)
local notation "I(" s ")" => permutationInversions r s

private theorem realPresentation_eq {χ : HeckeCharacter K} {d d' : RealCharacterData}
    (hd : IsRealCharacterPresentation hv (χ.infiniteComponent v) d)
    (hd' : IsRealCharacterPresentation hv (χ.infiniteComponent v) d') : d' = d := by
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have he (z : ℝˣ) : d'.character z = d.character z := by
    let x := Units.map e.symm.toMonoidHom z
    have hx : Units.map e.toMonoidHom x = z := Units.ext (e.apply_symm_apply _)
    rw [← hx]
    exact (hd' x).trans (hd x).symm
  have h (z : ℝˣ) : d'.character z = (d.inverse.character z)⁻¹ := by
    change d'.character z = ((d.character z)⁻¹)⁻¹
    rw [he z, inv_inv]
  have hchar : d'.character = d.character := DFunLike.ext _ _ he
  obtain ⟨hpar, hexp⟩ := RealCharacterData.parity_eq_and_exponent_eq_neg_of_inv d.inverse d' h
  cases d
  cases d'
  simp_all [RealCharacterData.inverse]

private def positiveDiagonal (y : Fin r → ℝ) (i : Fin r) : ℝˣ :=
  Units.mk0 (Real.exp (y i)) (Real.exp_pos _).ne'

private theorem torus_eq_positiveDiagonal (y : Fin r → ℝ) :
    torus y = Iwasawa.diagonalUnits (positiveDiagonal y) := Units.ext rfl

omit [TopologicalSpace D.cocycle.Extension] [IsTopologicalGroup D.cocycle.Extension] in
private theorem realTorus_mem_powerCenter (y : Fin r → ℝ) {a : E}
    (ha : p a = (Pᵥ).inclusion r (torus y)) : a ∈ M := by
  let y' (i : Fin r) := y i / n
  have hpow (i : Fin r) : positiveDiagonal y' i ^ n = positiveDiagonal y i := by
    apply Units.ext
    change Real.exp (y' i) ^ n = Real.exp (y i)
    rw [← Real.exp_nat_mul, show (n : ℝ) * y' i = y i from
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  change p a ∈ kpPowerCenterImage K r n c
  rw [ha, torus_eq_positiveDiagonal, ArchimedeanPlaceModel.inclusion_diagonalUnits]
  have hcoord : (fun i => (Pᵥ).unitIdele.toMonoidHom (positiveDiagonal y i)) =
      (fun i => (Pᵥ).unitIdele.toMonoidHom (positiveDiagonal y' i)) ^ n := by
    funext i
    rw [Pi.pow_apply, ← map_pow, hpow]
  rw [hcoord]
  exact diagonalMatrixUnits_pow_mem_kpPowerCenterImage c _

/-- The local integral at a real place, for any inverse Weyl lift and any right
argument, continues on the common root strip after reciprocal-factor normalization. -/
def KPRealPlaceIntertwiningNormalizationStatement : Prop :=
  have := ‹IsTopologicalGroup D.cocycle.Extension›;
  (primitiveRoots n K).Nonempty → IsCoveringMap p → ∀ (hA : ∀ a : A, a ^ n = 1),
  let W := (Pᵥ).coveredFactor p
  let q := (Pᵥ).coveredFactorProjection p
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let hc := kpNumberFieldAdelicProjection_ker_le_center D
  let hk := kpNumberFieldAdelicProjection_ker_pow D hA
  let L := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℝ) ≠ 0)
    q ((Pᵥ).coveredFactorProjection_surjective p hsurj) ((Pᵥ).coveredFactorProjection_ker_le_center p hc)
    ((Pᵥ).coveredFactorProjection_ker_pow p hk)).default.val
  ∀ (ξ : M →* ℂˣ) (l : Fin r → ℝ), IsKPEisensteinExponent D c ξ l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j, i < j → IsKPRootPowerHeckeCharacter D c ξ i j (χ i j)) →
    ∀ (s : Equiv.Perm (Fin r)) (b : W), q b = (permutation r ℝ s)⁻¹ →
    ∀ d : I(s) → RealCharacterData,
      (∀ ij, IsRealCharacterPresentation hv ((χ ij.val.1 ij.val.2).infiniteComponent v) (d ij)) →
    ∀ (f : E → ℂ), Continuous f → IsArchimedeanSmooth p f →
      (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
        (kpEisensteinTwist D c ν ξ) (flatBorelFamily p f ν)) →
    ∀ g : E, ∃ H : V → ℂ,
      DifferentiableOn ℂ H {ν | ∀ i j : Fin r, i < j →
        (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1} ∧
      ∀ ν : V, (∀ i j : Fin r, i < j → l j + (ν j).re < l i + (ν i).re) →
        let J := kpCoveredLocalIntertwiningIntegrand L W.subtype s b (flatBorelFamily p f ν) g
        let μ := Measure.pi fun _ : InversionRoot s => (volume : Measure ℝ)
        Integrable J μ ∧ H ν = (∏ ij : I(s), (d ij).lFactor.denominator
          ((n : ℂ) * (ν ij.val.1 - ν ij.val.2))) * ∫ x, J x ∂μ

theorem kpRealPlaceIntertwiningNormalization :
    KPRealPlaceIntertwiningNormalizationStatement D c hv U := by
  intro hζ hp hA W q hsurj hc hk L ξ l hl χ hχ s b hb d hd f hfc hf hind g
  let P := (Pᵥ)
  let ι := W.subtype
  let F := flatBorelFamily p f
  let I := kpCoveredLocalIntertwiningIntegral volume L ι
  let hq : Function.Surjective q := P.coveredFactorProjection_surjective p hsurj
  have hι (a : W) : p (ι a) = P.inclusion r (q a) :=
    (P.inclusion_coveredFactorProjection p a).symm
  let gReal := P.component (p g)
  let y := alpha gReal
  let a := positiveDiagonal y
  let u := npart gReal
  obtain ⟨aLift, haLift⟩ := hq (torus y)
  let g₀ := (ι (L u * aLift))⁻¹ * g
  have hg₀ : P.component (p g₀) ∈ unitaryCompact ℝ r := by
    have hIwa : u.val * torus y * (kpart gReal).val = gReal :=
      npart_mul_torus_mul_kpart gReal
    change (P.component.comp p) ((ι (L u * aLift))⁻¹ * g) ∈ _
    rw [map_mul, map_inv, show (P.component.comp p) (ι (L u * aLift)) = q (L u * aLift) from rfl,
      map_mul, haLift]
    have hLu : q (L u) = u.val := (glUpperUnipotentSplitting n _ q hq
      (P.coveredFactorProjection_ker_le_center p hc)
      (P.coveredFactorProjection_ker_pow p hk)).default.property u
    rw [hLu]
    change (u.val * torus y)⁻¹ * gReal ∈ _
    rw [← hIwa, inv_mul_cancel_left]
    exact (kpart gReal).property
  have hg : ι (L u) * (ι aLift * g₀) = g := by
    rw [← mul_assoc, ← map_mul]
    dsimp only [g₀]
    group
  have hcentral : ι (b * aLift * b⁻¹) ∈ M := by
    apply realTorus_mem_powerCenter D c hv (y ∘ s)
    rw [hι]
    apply congrArg (P.inclusion r)
    simp only [map_mul, map_inv, hb, haLift, inv_inv, torus_eq_positiveDiagonal]
    rw [permutation_inv, permutation_mul_diagonalUnits, mul_assoc, ← map_mul, inv_mul_cancel,
      map_one, mul_one]
    rfl
  let central : M := ⟨ι (b * aLift * b⁻¹), hcentral⟩
  let B (ν : V) := (kpEisensteinTwist D c ν ξ central : ℂ) *
    (borelHalfModulus p ⟨central, kpPowerCenterPreimage_le_borelPreimage D c central.property⟩ : ℂ)
  let C : ℂ := (kpRealInversionJacobian s a : ℂ)
  have hB : Differentiable ℂ B := by
    simp only [B, kpEisensteinTwist_apply]
    exact ((differentiable_borelHeightCharacter _).const_mul _).mul_const _
  let X := Fin 0 → ℝ
  let Kx : Compacts X := ⟨{0}, isCompact_singleton⟩
  have hKx (x : X) : x ∈ Kx := by
    change x ∈ ({0} : Set X)
    rw [Set.mem_singleton_iff]
    exact Subsingleton.elim x 0
  obtain ⟨J, hJ, hJval⟩ := kpRealCoveredIntertwiningJetContinuation D c hv U hζ hp hA
    ξ l hl χ hχ f hfc hf hind g₀ hg₀ s b hb X Kx 0 (fun _ => 1) (fun _ => 1)
    continuous_const contMDiff_const (fun _ => by rw [map_one]; exact one_mem _)
    contDiff_const (fun x hx => (hx (hKx x)).elim)
  let T := compactTestJetEval (F := ℂ) Kx 0 0
  let H (ν : V) := (B ν * C) * T (J ν)
  have hΓ (ν : V) : kpRealIntertwiningGammaProduct n s
      (fun i j => realCompletionCharacterData hv ((χ i j).infiniteComponent v)) ν =
      ∏ ij : I(s), (d ij).lFactor.denominator ((n : ℂ) * (ν ij.val.1 - ν ij.val.2)) := by
    unfold kpRealIntertwiningGammaProduct
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun ij _ => ?_
    dsimp only
    rw [realPresentation_eq hv (hd ij) (isRealCharacterPresentation_realCompletionCharacterData hv _)]
  refine ⟨H, (hB.mul_const C).differentiableOn.mul (T.differentiable.comp_differentiableOn hJ), ?_⟩
  intro ν hν
  have hconv := kpRealCoveredIntertwiningConvergence D c hv U hp.isLocalHomeomorph hA _
    (fun i => l i + (ν i).re) (hl.twist D c ν) hν (F ν)
    (continuous_flatBorelFamily_apply hp.isLocalHomeomorph.continuous hfc ν) (hind ν)
  have hcov := kpRealCoveredBorelLaw (n := n) (Nat.cast_ne_zero.mpr (NeZero.ne n)) hq
    (P.coveredFactorProjection_ker_le_center p hc)
    (P.coveredFactorProjection_ker_pow p hk) ι (F ν) hconv.1 hconv.2 s b hb
  have ha : q aLift = Iwasawa.diagonalUnits a := haLift.trans (torus_eq_positiveDiagonal y)
  have hIg : I s b (F ν) g = B ν * C * I s b (F ν) g₀ := by
    calc
      _ = I s b (F ν) (ι (L u) * (ι aLift * g₀)) := congrArg (I s b (F ν)) hg.symm
      _ = I s b (F ν) (ι aLift * g₀) := hcov.1 u _
      _ = _ := hcov.2 a aLift ha (B ν) (fun z => (hind ν).1 central z) g₀
  have hval := hJval ν hν (0 : X)
  change T (J ν) = _ at hval
  rw [map_one, one_mul, one_mul, hΓ] at hval
  refine ⟨hconv.2 s b hb g, ?_⟩
  change H ν = _ * I s b (F ν) g
  dsimp only [H]
  rw [hval, hIg]
  ring

end Langlands.KazhdanPatterson
