import Langlands.Global.AdelicEisensteinUnitaryGrowthStatement
import Langlands.Global.AdelicNormOneEnvelopingAdjoint
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral

/-! # Enveloping differentiation of integrals of uniformly growing families -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  Langlands.Geometry.Manifold Langlands.Algebra.SignedCartanCasimir

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Ev" => finitePlotSmoothEvaluation F G
local notation "Act" => adelicEnvelopingAction F G hsmooth hcalc
local notation "W" => smoothModel F d
local notation "I" => 𝓘(ℝ, W)
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "word" => adelicDirectionalWordEnveloping hsmooth

/-- An integrable coefficient times a family with uniform moderate growth and one open finite
level integrates to a smooth rational-invariant adelic function. Every enveloping operator
passes under the integral. The growth condition is needed on the support of the coefficient. -/
def UniformGrowthPacketCalculusStatement : Prop :=
  0 < N →
  ∀ {Y : Type} [MeasurableSpace Y] (mY : Measure Y) (b : Y → ℂ), Integrable b mY →
    ∀ (f : Y → S) (L : Subgroup Gf) (R : ℝ), IsOpen (L : Set Gf) →
      IsUniformGrowthFamily rho hsmooth hcalc L R f (Function.support b) →
      (∀ g : A, AEStronglyMeasurable (fun x => b x * Ev (f x) g) mY) →
      ∃ Ψ : S, IsFixedByFiniteSubgroup F G L Ψ ∧
        ∀ u : U, ∀ g : A,
          Integrable (fun x => b x * Ev (Act u (f x)) g) mY ∧
          Ev (Act u Ψ) g = ∫ x, b x * Ev (Act u (f x)) g ∂mY

section Integral

variable {Y : Type}

private def packetIntegrand (b : Y → ℂ) (f : Y → S) (u : U) (x : Y) (g : A) : ℂ :=
  b x * Ev (Act u (f x)) g

local notation "Fv" => packetIntegrand hsmooth hcalc

private theorem packetIntegrand_one (b : Y → ℂ) (f : Y → S) (x : Y) (g : A) :
    Fv b f 1 x g = b x * Ev (f x) g := by
  rw [packetIntegrand, map_one, Module.End.one_apply]

private def packetIntegrandLinear (b : Y → ℂ) (f : Y → S) (x : Y) (g : A) : U →ₗ[ℂ] ℂ where
  toFun := fun u => Fv b f u x g
  map_add' u v := by
    simp only [packetIntegrand, map_add, LinearMap.add_apply, Pi.add_apply, mul_add]
  map_smul' z u := by
    simp only [packetIntegrand, map_smul, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, mul_left_comm (b x)]

variable [MeasurableSpace Y]

set_option maxHeartbeats 1000000 in
private theorem packetIntegrand_dominated (mY : Measure Y) (b : Y → ℂ) (f : Y → S)
    (hN : 0 < N) {L : Subgroup Gf} {R : ℝ}
    (hb : Integrable b mY) (hGrowth : IsUniformGrowthFamily rho hsmooth hcalc L R f (Function.support b))
    (u : U) (g₀ : A) : ∃ V ∈ 𝓝 g₀, ∃ dY : Y → ℝ, Integrable dY mY ∧
      ∀ x g, g ∈ V → ‖Fv b f u x g‖ ≤ dY x := by
  obtain ⟨B, hB⟩ := hGrowth.2 u
  let σ (g : A) := RepresentationGrowth.adelicSourceNorm F G rho g ^ R
  let M := σ g₀ + 1
  have hσ : ContinuousAt σ g₀ :=
    (Real.continuousAt_rpow_const _ R (Or.inl
      (RepresentationGrowth.adelicSourceNorm_pos F G rho hN g₀).ne')).comp
      (continuous_adelicSourceNorm rho).continuousAt
  refine ⟨{g | σ g < M}, hσ.eventually (gt_mem_nhds (lt_add_one _)),
    fun x => (|B| * M) * ‖b x‖, hb.norm.const_mul _, ?_⟩
  intro x g hg
  by_cases hx : b x = 0
  · simp [packetIntegrand, hx]
  have hσ0 : 0 ≤ σ g := Real.rpow_nonneg
    (RepresentationGrowth.adelicSourceNorm_pos F G rho hN _).le _
  rw [show ‖Fv b f u x g‖ = ‖b x‖ * ‖Ev (Act u (f x)) g‖ from norm_mul _ _]
  calc
    _ ≤ ‖b x‖ * (B * σ g) := mul_le_mul_of_nonneg_left (hB x hx g) (norm_nonneg _)
    _ ≤ ‖b x‖ * (|B| * M) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (le_abs_self _) hg.le hσ0 (abs_nonneg _))
        (norm_nonneg _)
    _ = _ := mul_comm _ _

set_option maxHeartbeats 800000 in
omit [MeasurableSpace Y] in
private theorem packetIntegrand_contMDiff (b : Y → ℂ) (f : Y → S) (c : Gf) (u : U) (x : Y) :
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : G∞ => Fv b f u x (pair F G z c)) := by
  intro _ _
  let slice := finitePlotSmoothSlice F G c (Act u (f x))
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ slice.val :=
    (isPlotSmooth_iff_contMDiff F G hsmooth _).mp slice.property
  change ContMDiff I 𝓘(ℝ, ℂ) ∞ ((ContinuousLinearMap.mul ℝ ℂ (b x)) ∘ slice.val)
  exact ((ContinuousLinearMap.mul ℝ ℂ (b x)).contDiff.contMDiff).comp hs

set_option maxHeartbeats 800000 in
omit [MeasurableSpace Y] in
private theorem packetIntegrand_directionalValue (b : Y → ℂ) (f : Y → S) (c : Gf)
    (u : U) (x : Y) (X : W) :
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    let := smoothLieGroup F G hsmooth
    let : LieGroup I (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
    let gen (Z : GroupLieAlgebra I G∞) : U := realGenerator Z
    groupDirectionalValue I X (fun z : G∞ => Fv b f u x (pair F G z c)) =
      fun z : G∞ => Fv b f (gen X * u) x (pair F G z c) := by
  intro _ _ _ _ gen
  let y := Act u (f x)
  let s (z : G∞) := Ev y (pair F G z c)
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s :=
    (isPlotSmooth_iff_contMDiff F G hsmooth _).mp (finitePlotSmoothSlice F G c y).property
  change groupDirectionalValue I X (b x • s) = _
  funext z
  rw [groupDirectionalValue_const_smul I X (b x) hs z]
  change b x * groupDirectionalValue I X s z = b x * Ev (Act (gen X * u) (f x)) (pair F G z c)
  rw [map_mul, Module.End.mul_apply]
  have hgen : Act (gen X) = finitePlotSmoothDifferentialAction F G hsmooth X :=
    finitePlotSmoothEnvelopingAction_real_generator F G hsmooth hcalc X
  rw [hgen]
  exact congrArg (b x * ·) (evaluate_finitePlotSmoothDifferentialAction F G hsmooth X y z c).symm

set_option maxHeartbeats 1600000 in
private theorem packetIntegrand_aestronglyMeasurable (mY : Measure Y) (b : Y → ℂ) (f : Y → S)
    (hMeas : ∀ g : A, AEStronglyMeasurable (fun x => b x * Ev (f x) g) mY)
    (u : U) (g : A) : AEStronglyMeasurable (fun x => Fv b f u x g) mY := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup I (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let gen (X : GroupLieAlgebra I G∞) : U := realGenerator X
  let value := packetIntegrandLinear hsmooth hcalc b f
  have hMeasWord (w : List W) (g : A) :
      AEStronglyMeasurable (fun x => Fv b f (word w) x g) mY := by
    induction w generalizing g with
    | nil =>
      change AEStronglyMeasurable (fun x => Fv b f 1 x g) mY
      simpa only [packetIntegrand_one] using hMeas g
    | cons X w ih =>
      let c := finite F G g
      let z := infinite F G g
      have he : pair F G z c = g := pair_projections F G g
      change AEStronglyMeasurable (fun x => Fv b f (gen X * word w) x g) mY
      have h := aestronglyMeasurable_groupDirectionalValue
        (fun x => packetIntegrand_contMDiff hsmooth hcalc b f c (word w) x)
        (fun a => ih (pair F G a c)) X z
      simpa only [packetIntegrand_directionalValue, he] using h
  obtain ⟨coef, hcoef⟩ := exists_adelicDirectionalWordExpansion hsmooth u
  rw [← hcoef]
  have he (x : Y) :
      Fv b f (coef.sum fun w z => z • word w) x g =
        ∑ w ∈ coef.support, coef w • Fv b f (word w) x g := by
    change value x g (∑ w ∈ coef.support, coef w • word w) = _
    simp only [map_sum, map_smul]
    rfl
  let terms (w : List W) : Y → ℂ := coef w • fun x => Fv b f (word w) x g
  have hsum : (fun x => Fv b f (coef.sum fun w z => z • word w) x g) =
      ∑ w ∈ coef.support, terms w := by
    funext x
    rw [he x]
    let eval : (Y → ℂ) →+ ℂ :=
      { toFun := fun v => v x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change (∑ w ∈ coef.support, eval (terms w)) = eval (∑ w ∈ coef.support, terms w)
    exact (map_sum eval _ _).symm
  rw [hsum]
  exact Finset.aestronglyMeasurable_sum coef.support
    (fun w _ => (hMeasWord w g).const_smul (coef w))

set_option maxHeartbeats 1600000 in
private theorem packetIntegral_contMDiff_slice (mY : Measure Y) (b : Y → ℂ) (f : Y → S) (c : Gf)
    (hMeas : ∀ u g, AEStronglyMeasurable (fun x => Fv b f u x g) mY)
    (hDom : ∀ (u : U) (g₀ : A), ∃ V ∈ 𝓝 g₀, ∃ dY : Y → ℝ, Integrable dY mY ∧
      ∀ x g, g ∈ V → ‖Fv b f u x g‖ ≤ dY x) :
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hsmooth
    let := smoothLieGroup F G hsmooth
    let : LieGroup I (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
    let gen (X : GroupLieAlgebra I G∞) : U := realGenerator X
    (∀ u, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : G∞ => ∫ x, Fv b f u x (pair F G z c) ∂mY)) ∧
    (∀ u (X : GroupLieAlgebra I G∞),
      groupDirectionalValue I X (fun z : G∞ => ∫ x, Fv b f u x (pair F G z c) ∂mY) =
        fun z : G∞ => ∫ x, Fv b f (gen X * u) x (pair F G z c) ∂mY) := by
  intro _ _ _ _ gen
  let p (z : G∞) := pair F G z c
  have hPair : Continuous p :=
    (AdelicGroupPoints.split F G).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hDomSlice (u : U) (z : G∞) :
      ∃ V ∈ 𝓝 z, ∃ dY : Y → ℝ, Integrable dY mY ∧
        ∀ x t, t ∈ V → ‖Fv b f u x (p t)‖ ≤ dY x := by
    obtain ⟨V, hV, bd, hbd, hbound⟩ := hDom u (p z)
    exact ⟨p ⁻¹' V, hPair.continuousAt.preimage_mem_nhds hV, bd, hbd,
      fun x t ht => hbound x _ ht⟩
  exact contMDiff_integral_of_dominated_invariantDerivatives
    (E := W) (G := G∞) (f := fun u x z => Fv b f u x (p z))
    (fun X u => gen X * u) (packetIntegrand_contMDiff hsmooth hcalc b f c)
    (fun u x X => packetIntegrand_directionalValue hsmooth hcalc b f c u x X)
    (fun u z => hMeas u (p z)) hDomSlice

private def packetIntegral (mY : Measure Y) (b : Y → ℂ) (f : Y → S) (u : U) (g : A) : ℂ :=
  ∫ x, packetIntegrand hsmooth hcalc b f u x g ∂mY

local notation "J" => packetIntegral hsmooth hcalc

set_option maxHeartbeats 1200000 in
private theorem packetIntegral_linear_extension (mY : Measure Y) (b : Y → ℂ) (f : Y → S) (Ψ : S)
    (hIntegrable : ∀ u g, Integrable (fun x => Fv b f u x g) mY)
    (hWord : ∀ w : List W, Ev (Act (word w) Ψ) = J mY b f (word w)) (u : U) (g : A) :
    Ev (Act u Ψ) g = J mY b f u g := by
  let value := packetIntegrandLinear hsmooth hcalc b f
  let Q : U →ₗ[ℂ] ℂ :=
    { toFun := fun z => J mY b f z g
      map_add' := fun z w => by
        change (∫ x, value x g (z + w) ∂mY) = (∫ x, value x g z ∂mY) + ∫ x, value x g w ∂mY
        simp only [map_add]
        exact integral_add (hIntegrable z g) (hIntegrable w g)
      map_smul' := fun z w => by
        change (∫ x, value x g (z • w) ∂mY) = z • ∫ x, value x g w ∂mY
        simp only [map_smul]
        exact integral_smul z _ }
  let P : U →ₗ[ℂ] ℂ :=
    { toFun := fun z => Ev (Act z Ψ) g
      map_add' := fun z w => by simp only [map_add, LinearMap.add_apply, Pi.add_apply]
      map_smul' := fun z w => by simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply,
        RingHom.id_apply] }
  change P u = Q u
  obtain ⟨coef, hcoef⟩ := exists_adelicDirectionalWordExpansion hsmooth u
  rw [← hcoef]
  change P (∑ w ∈ coef.support, coef w • word w) = Q (∑ w ∈ coef.support, coef w • word w)
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun w _ => congrArg (coef w • ·) (congrFun (hWord w) g)

end Integral

set_option maxHeartbeats 2400000 in
theorem uniformGrowthPacketCalculus : UniformGrowthPacketCalculusStatement rho hsmooth hcalc := by
  intro hN Y _ mY b hb f L R hL hGrowth hMeas
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup I (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let LieG := GroupLieAlgebra I G∞
  let gen (X : LieG) : U := realGenerator X
  let Fv := packetIntegrand hsmooth hcalc b f
  let J := packetIntegral hsmooth hcalc mY b f
  have hMeasAll (u : U) (g : A) : AEStronglyMeasurable (fun x => Fv u x g) mY :=
    packetIntegrand_aestronglyMeasurable hsmooth hcalc mY b f hMeas u g
  have hDom (u : U) (g₀ : A) : ∃ V ∈ 𝓝 g₀, ∃ dY : Y → ℝ, Integrable dY mY ∧
      ∀ x g, g ∈ V → ‖Fv u x g‖ ≤ dY x :=
    packetIntegrand_dominated rho hsmooth hcalc mY b f hN hb hGrowth u g₀
  have hIntegrable (u : U) (g : A) : Integrable (fun x => Fv u x g) mY := by
    obtain ⟨V, hV, bd, hbd, hle⟩ := hDom u g
    exact hbd.mono' (hMeasAll u g) (Eventually.of_forall fun x => hle x g (mem_of_mem_nhds hV))
  have hLJ (l : Gf) (hl : l ∈ L) (g : A) : J 1 (g * ofFinite F G l) = J 1 g := by
    change (∫ x, packetIntegrand hsmooth hcalc b f 1 x (g * ofFinite F G l) ∂mY) =
      ∫ x, packetIntegrand hsmooth hcalc b f 1 x g ∂mY
    apply integral_congr_ae
    filter_upwards [] with x
    rw [packetIntegrand_one, packetIntegrand_one]
    by_cases hx : b x = 0
    · simp [hx]
    exact congrArg (fun z : S => b x * Ev z g) (hGrowth.1 x hx l hl)
  have hJ (c : Gf) :
      (∀ u, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun z : G∞ => J u (pair F G z c))) ∧
      (∀ u (X : LieG),
        groupDirectionalValue I X (fun z : G∞ => J u (pair F G z c)) =
          fun z : G∞ => J (gen X * u) (pair F G z c)) :=
    packetIntegral_contMDiff_slice hsmooth hcalc mY b f c hMeasAll hDom
  have hC : Continuous (J 1) := by
    refine continuous_iff_continuousAt.mpr fun g => ?_
    let c := finite F G g
    let l (x : A) := c⁻¹ * finite F G x
    have hl : Continuous l := continuous_const.mul (finite F G).continuous
    have hlg : l g ∈ L := by
      change c⁻¹ * c ∈ L
      rw [inv_mul_cancel]
      exact L.one_mem
    have hSlice : Continuous (fun x : A => J 1 (pair F G (infinite F G x) c)) :=
      ((hJ c).1 1).continuous.comp (infinite F G).continuous
    refine hSlice.continuousAt.congr ?_
    filter_upwards [hl.continuousAt (hL.mem_nhds hlg)] with x hx
    have hlx : c * l x = finite F G x := mul_inv_cancel_left c _
    have hProd : pair F G (infinite F G x) c * ofFinite F G (l x) = x := by
      rw [ofFinite_eq_pair, AdelicGroupPoints.pair_mul, mul_one, hlx, pair_projections]
    exact (hLJ (l x) hx _).symm.trans (congrArg (J 1) hProd)
  have hRat : IsLeftInvariantUnder F G (rationalSubgroup F G) (J 1) := by
    rintro r ⟨q, rfl⟩ g
    exact integral_congr_ae (Eventually.of_forall fun x =>
      congrArg (b x * ·) ((Act 1 (f x)).val.val.property q g))
  let Ψ := ofRationalSmoothFunction F G (J 1) hRat
    ⟨hC, fun c => (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr ((hJ c).1 1), L, hL, hLJ⟩
  have hΨ : Ev Ψ = J 1 := rfl
  have hWord (w : List W) : Ev (Act (word w) Ψ) = J (word w) := by
    induction w with
    | nil =>
      change Ev (Act 1 Ψ) = J 1
      rw [map_one, Module.End.one_apply, hΨ]
    | cons X w ih =>
      funext g
      let c := finite F G g
      let z := infinite F G g
      have he : pair F G z c = g := pair_projections F G g
      change Ev (Act (gen X * word w) Ψ) g = J (gen X * word w) g
      rw [← he, map_mul, Module.End.mul_apply,
        show Act (gen X) = finitePlotSmoothDifferentialAction F G hsmooth X from
          finitePlotSmoothEnvelopingAction_real_generator F G hsmooth hcalc X]
      change evaluate F G ((finitePlotSmoothDifferentialAction F G hsmooth X)
        (Act (word w) Ψ)).val (pair F G z c) = _
      rw [evaluate_finitePlotSmoothDifferentialAction]
      change groupDirectionalValue I X (fun t : G∞ => Ev (Act (word w) Ψ) (pair F G t c)) z = _
      rw [ih]
      exact congrFun ((hJ c).2 (word w) X) z
  refine ⟨Ψ, fun l hl => ?_, fun u g => ⟨hIntegrable u g, ?_⟩⟩
  · apply finitePlotSmoothEvaluation_injective F G
    exact funext (hLJ l hl)
  · exact packetIntegral_linear_extension hsmooth hcalc mY b f Ψ hIntegrable hWord u g

end Langlands.Global
