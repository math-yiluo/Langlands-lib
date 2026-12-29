import Langlands.Endoscopy.LieKernel.StationaryOrbit
import Langlands.Endoscopy.LieKernel.StationaryLocal
import Langlands.Endoscopy.LieKernel.StationaryGauss

/-! # The contribution of a critical point of the orbital phase -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter _root_.Topology Set Metric
open GroupScheme.Lie CharZeroLocalField Norms ActionOrbital StationaryAlgebra
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances ENNReal

universe u

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {N : P.Normalization} {x y z : Space G}

omit [CharZero F] in
theorem trivial_near (ψ : UnitaryAdditiveCharacter F) : ∀ᶠ t in 𝓝 (0 : F), ψ.complex t = 1 := by
  exact ((isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex).isOpen_fiber 1).mem_nhds
    (AddChar.map_zero_eq_one _)

abbrev phaseLinear (B : Pairing G) (y : Space G) : Space G →L[F] F :=
  (B.form.flip y).toContinuousLinearMap

abbrev phaseValue (P : Kernel G ψ) (y : Space G) (a : F) (v : Space G) : ℂ :=
  ψ.complex (a * P.pairing.form v y)

abbrev term (P : Kernel G ψ) (y z : Space G)
    (q : LinearMap.BilinForm F (Space G ⧸ Cartan G y)) (a : F) : ℂ :=
  Theta.weilIndex (fun v => ψ.complex (a * q v v / 2)) * phaseValue P y a z

abbrev contribution (P : Kernel G ψ) (N : P.Normalization) (y z : Space G)
    (q : LinearMap.BilinForm F (Space G ⧸ Cartan G y)) (a : F) : ℂ :=
  (N.a / N.b y) • ((↑(lieDiscriminantFactor F z * lieDiscriminantFactor F (a • y)) : ℂ)⁻¹ *
    term P y z q a)

private theorem grad_injective (hy : Regular G y) (hz : Regular G z) (hzy : z ∈ Cartan G y) :
    Function.Injective (deriv y ∘L (deriv z ∘L (tangent y).subtypeL)) := by
  have hi := (WeylConcrete.lieDiscriminant_eq_det_adRange hy
    (v := ⟨z, hzy⟩) (cartan_eq hy hz hzy)).2
  have hj := (WeylConcrete.lieDiscriminant_eq_det_adRange hy
    (v := ⟨y, self_mem_cartan y⟩) rfl).2
  intro u v h
  exact hi (hj (Subtype.ext h))

private theorem cubic_estimate (hG : IsConnectedReductive G) {hy : Regular G y} (A : Chart P N hy)
    (hz : Regular G z) (hzy : z ∈ Cartan G y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ w : tangent y in 𝓝 (0 : tangent y),
      ‖P.pairing.form ((A.e w.val)⁻¹ • z) y - P.pairing.form z y -
        P.pairing.form ⁅w.val, z⁆ ⁅y, w.val⁆ / 2‖ ≤ M * ‖w‖ ^ 3 := by
  let L := phaseLinear P.pairing y
  refine ⟨‖L‖ * A.D * ‖z‖, mul_nonneg (mul_nonneg (norm_nonneg _) A.pos.le) (norm_nonneg _), ?_⟩
  have ht : Tendsto (fun w : tangent y => w.val) (𝓝 0) (𝓝 0) := continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually A.estimates] with w hw
  have hz0 : L ⁅z, w.val⁆ = 0 := by
    change P.pairing.form _ y = 0
    rw [P.pairing.symmetric.eq]
    exact WeylCartanFacts.form_cartan_bracket hz P.pairing (mem_cartan_symm hzy) w.val
  have h₂ : L ⁅⁅z, w.val⁆, w.val⁆ = P.pairing.form ⁅w.val, z⁆ ⁅y, w.val⁆ := by
    change P.pairing.form ⁅⁅z, w.val⁆, w.val⁆ y = _
    rw [← lie_skew ⁅z, w.val⁆ w.val, map_neg, LinearMap.neg_apply,
      form_skew hG P.pairing hy w.val ⁅z, w.val⁆ y, neg_neg,
      ← lie_skew z w.val, ← lie_skew w.val y, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have hb := (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw z).2.2 (norm_nonneg L))
  rw [map_sub, map_sub, map_sub, map_smul L (2 : F)⁻¹, hz0, sub_zero, h₂, smul_eq_mul, inv_mul_eq_div] at hb
  refine hb.trans_eq ?_
  change ‖L‖ * (A.D * ‖w‖ ^ 3 * ‖z‖) = _
  ring

/-- Evaluate the critical part over one open piece of the orbit quotient. -/
theorem critical (hP : P.IsKernel) (hx : Regular G x) {hy : Regular G y} (A : Chart P N hy)
    (hzy : z ∈ Cartan G y) (hzx : ∃ g : rationalPoints G, g • x = z)
    (q : LinearMap.BilinForm F (Space G ⧸ Cartan G y)) (hs : q.IsSymm) (hn : q.Nondegenerate)
    (hq : ∀ h k, q ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) = P.pairing.form ⁅h, z⁆ ⁅y, k⁆)
    (p : OrbitSpace x) (hp : point x p = z) (O : Set (OrbitSpace x)) (hO : O ∈ 𝓝 p) :
    ∃ s : Set (OrbitSpace x), IsOpen s ∧ p ∈ s ∧ s ⊆ O ∧
      ∀ᶠ C : ℝ in atTop, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a : F, ‖a‖ * r ^ 2 = C →
        ∀ f : OrbitSpace x → ℂ, Integrable f (P.measures x hx).ν →
        (∀ t ∈ s, ‖deriv y (point x t)‖ ≤ r → f t = phaseValue P y a (point x t)) →
        (∫ t in s ∩ {t | ‖deriv y (point x t)‖ ≤ r}, f t ∂(P.measures x hx).ν) =
          contribution P N y z q a := by
  have : T2Space (OrbitSpace x) := leftQuotient_t2Space _ (P.measures x hx).closed
  have : ProperSpace (tangent y) := FiniteDimensional.proper F _
  obtain ⟨hz, c, hc, hm, he⟩ : Regular G z ∧ ∃ c : tangent y → OrbitSpace x,
      IsOpenEmbedding (fun w : A.U => c w) ∧
      ((ENNReal.ofReal (N.a / N.b y) • pairingSelfDualMeasure ψ
        (P.pairing.form.restrict (tangent y))).restrict A.U).map c =
          (P.measures x hx).ν.restrict (c '' A.U) ∧
      ∀ w, point x (c w) = (A.e w)⁻¹ • z := by
    obtain ⟨g, rfl⟩ := hzx
    exact ⟨regular_smul g hx, orbit_chart hP hx A g hzy⟩
  have hc₀ : point x (c 0) = z := by rw [he, Submodule.coe_zero, A.zero, inv_one, one_smul]
  have hpc : p = c 0 := point_injective x (hp.trans hc₀.symm)
  subst p
  let δ := fun t => deriv y (point x t)
  let ℓ := fun t => P.pairing.form (point x t) y
  let Q := fun w : tangent y => P.pairing.form ⁅w.val, z⁆ ⁅y, w.val⁆ / 2
  let I := fun a : F => (↑(lieDiscriminantFactor F z * lieDiscriminantFactor F (a • y)) : ℂ)⁻¹ *
    Theta.weilIndex (fun v => ψ.complex (a * q v v / 2))
  let D := deriv y ∘L (deriv z ∘L (tangent y).subtypeL)
  have hd : HasFDerivAt (δ ∘ c) D 0 := by
    have hd₁ := (A.derivative z).comp (0 : tangent y) (tangent y).subtypeL.hasFDerivAt
    rw [show δ ∘ c = deriv y ∘ ((fun w => (A.e w)⁻¹ • z) ∘ (tangent y).subtypeL) by
      funext w; exact congrArg (deriv y) (he w)]
    exact (deriv y).hasFDerivAt.comp _ hd₁
  have h₀ : δ (c 0) = 0 := by
    unfold δ
    rw [hc₀]
    exact LinearMap.mem_ker.mp hzy
  obtain ⟨M, hM, he₃⟩ := cubic_estimate hP.reductive A hz hzy
  have he' : ∀ᶠ w : tangent y in 𝓝 (0 : tangent y), ‖ℓ (c w) - ℓ (c 0) - Q w‖ ≤ M * ‖w‖ ^ 3 := by
    unfold ℓ
    rw [hc₀]
    filter_upwards [he₃] with w hw
    rw [he]
    exact hw
  obtain ⟨R, -, hR⟩ := StationaryGauss.integral_of_contains_ball P hy hz hzy q hs hn hq
    (fun v => ‖v‖) continuous_norm norm_scale_space
  have h := one_patch (R := R) A.nhds A.meas (c := c) hc
    (div_nonneg N.positive.le (N.toralPositive y hy).le) hm δ ℓ ψ.complex (trivial_near ψ)
    (grad_injective hy hz hzy) hd h₀ Q hM he' I (by
      intro a ha r hr har L hLc hLo hL
      rw [field_norm] at har
      have hi := hR a r ha hr (regular_scale hP.reductive ha hy) har L hLc hLo hL
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)) hi
      change ψ.complex (a * (P.pairing.form ⁅w.val, z⁆ ⁅y, w.val⁆ / 2)) = _
      rw [hq, mul_div_assoc]) hO
  have hℓ : ℓ (c 0) = P.pairing.form z y := by unfold ℓ; rw [hc₀]
  simp only [hℓ, I, mul_assoc] at h
  exact h

end Langlands.Endoscopy.LieKernel.Stationary
