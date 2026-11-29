import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.AdelicHaarUnimodularityProof
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integration by parts on the norm-one rational quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

private theorem integral_comp_measurePreserving {X : Type*} [MeasurableSpace X] {mu : Measure X}
    {p : X → X} (hp : MeasurePreserving p mu mu) {f : X → ℂ} (hf : Integrable f mu) :
    ∫ x, f (p x) ∂mu = ∫ x, f x ∂mu := by
  have h := integral_map hp.measurable.aemeasurable (hp.map_eq.symm ▸ hf.aestronglyMeasurable)
  rw [hp.map_eq] at h
  exact h.symm

/-- Integrating an integrable derivative transported by measure-preserving maps gives zero.
Fubini supplies interval integrability on almost every orbit, including on a noncompact space. -/
private theorem integral_derivative_eq_zero {X : Type*} [MeasurableSpace X]
    (mu : Measure X) [SFinite mu] (R : ℝ → X → X)
    (hRm : Measurable (Function.uncurry R)) (hR : ∀ t, MeasurePreserving (R t) mu mu)
    {f D : X → ℂ} (hf : Integrable f mu) (hD : Integrable D mu)
    (hDeriv : ∀ x t, HasDerivAt (fun s => f (R s x)) (D (R t x)) t) :
    ∫ x, D x ∂mu = 0 := by
  let dt := (volume : Measure ℝ).restrict (Ioc 0 1)
  have ht : dt Set.univ = 1 := by simp [dt, Real.volume_Ioc]
  let : IsFiniteMeasure dt := ⟨ht ▸ ENNReal.one_lt_top⟩
  have hmp : MeasurePreserving (fun z : ℝ × X => (z.1, R z.1 z.2)) (dt.prod mu) (dt.prod mu) :=
    (MeasurePreserving.id dt).skew_product hRm (Eventually.of_forall fun t => (hR t).map_eq)
  have hprod : Integrable (fun z : ℝ × X => D (R z.1 z.2)) (dt.prod mu) :=
    hmp.integrable_comp_of_integrable (hD.comp_snd dt)
  have hswap : Integrable (fun z : X × ℝ => D (R z.2 z.1)) (mu.prod dt) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hprod
  have horbit : (fun x => ∫ t, D (R t x) ∂dt) =ᵐ[mu] fun x => f (R 1 x) - f (R 0 x) := by
    filter_upwards [hswap.prod_right_ae] with x hx
    have hInt : IntervalIntegrable (fun t => D (R t x)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hx
    change ∫ t in Ioc (0 : ℝ) 1, D (R t x) = f (R 1 x) - f (R 0 x)
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 from zero_le_one)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hDeriv x t) hInt
  calc
    ∫ x, D x ∂mu = ∫ t, ∫ x, D (R t x) ∂mu ∂dt := by
      simp_rw [integral_comp_measurePreserving (hR _) hD]
      rw [integral_const, measureReal_def, ht, ENNReal.toReal_one, one_smul]
    _ = ∫ x, ∫ t, D (R t x) ∂dt ∂mu := integral_integral_swap hprod
    _ = ∫ x, f (R 1 x) - f (R 0 x) ∂mu := integral_congr_ae horbit
    _ = 0 := by
      change ∫ x, (f ∘ R 1) x - (f ∘ R 0) x ∂mu = 0
      rw [integral_sub ((hR 1).integrable_comp_of_integrable hf) ((hR 0).integrable_comp_of_integrable hf)]
      change (∫ x, f (R 1 x) ∂mu) - (∫ x, f (R 0 x) ∂mu) = 0
      rw [integral_comp_measurePreserving (hR 1) hf, integral_comp_measurePreserving (hR 0) hf, sub_self]

namespace AdelicGroupPoints

open GroupScheme

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "H" => normOneSubgroup F G
local notation "Q" => NormOneRationalQuotient F G
local notation "Γ" => rationalNormOneSubgroup F G
local notation "nu" => normOneRationalQuotientHaarMeasure F G

/-- The two directional derivatives are adjoint with a minus sign in the norm-one pairing,
provided the original product and the two differentiated products are integrable. -/
def NormOnePairingIntegrationByPartsStatement : Prop :=
  IsConnectedReductive G → ∀ (c : ℝ → H), Continuous c →
    let R (t : ℝ) := LeftCosetSpace.rightTranslate Γ (c t)
    ∀ (f g df dg : Q → ℂ),
      Integrable (fun q => f q * star (g q)) nu →
      Integrable (fun q => df q * star (g q)) nu →
      Integrable (fun q => f q * star (dg q)) nu →
      (∀ q t, HasDerivAt (fun s => f (R s q)) (df (R t q)) t) →
      (∀ q t, HasDerivAt (fun s => g (R s q)) (dg (R t q)) t) →
      (∫ q, df q * star (g q) ∂nu) = -(∫ q, f q * star (dg q) ∂nu)

set_option maxHeartbeats 1600000 in
theorem normOnePairingIntegrationByParts : NormOnePairingIntegrationByPartsStatement (F := F) (G := G) := by
  intro hG c hc R f g df dg hFg hDg hFd hF hG'
  let : IsFiniteMeasure nu :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F G hG
  let : (Measure.haar : Measure H).IsMulRightInvariant :=
    adelicHaarUnimodularity.1 F G hG.smooth hG.connectedSpace
  have hRc : Continuous (Function.uncurry R) := by
    rw [← (IsOpenQuotientMap.id.prodMap (LeftCosetSpace.isOpenQuotientMap_mk Γ)).continuous_comp_iff]
    change Continuous (fun z : ℝ × H => LeftCosetSpace.mk Γ (z.2 * c z.1))
    exact (LeftCosetSpace.continuous_mk Γ).comp (continuous_snd.mul (hc.comp continuous_fst))
  have hR (t : ℝ) : MeasurePreserving (R t) nu nu :=
    measurePreserving_rightTranslate_normOneRationalQuotientHaarMeasure F G (c t)
  let D (q : Q) := df q * star (g q) + f q * star (dg q)
  have hz := integral_derivative_eq_zero nu R hRc.measurable hR hFg (D := D) (hDg.add hFd)
    (fun q t => (hF q t).mul (hG' q t).star)
  change ∫ q, df q * star (g q) + f q * star (dg q) ∂nu = 0 at hz
  rw [integral_add hDg hFd] at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- Repeated integration by parts transposes a word of right-orbit derivatives by
reversing its order and multiplying by the sign of its length. -/
theorem normOnePairingIntegrationByParts_word (hG : IsConnectedReductive G)
    {I : Type*} (c : I → ℝ → H) (hc : ∀ i, Continuous (c i))
    (f g : List I → Q → ℂ)
    (hint : ∀ u v, Integrable (fun q => f u q * star (g v q)) nu)
    (hf : ∀ i u q t, HasDerivAt (fun s => f u (LeftCosetSpace.rightTranslate Γ (c i s) q))
      (f (i :: u) (LeftCosetSpace.rightTranslate Γ (c i t) q)) t)
    (hg : ∀ i v q t, HasDerivAt (fun s => g v (LeftCosetSpace.rightTranslate Γ (c i s) q))
      (g (i :: v) (LeftCosetSpace.rightTranslate Γ (c i t) q)) t) :
    ∀ u v, (∫ q, f u q * star (g v q) ∂nu) =
      (-1 : ℂ) ^ u.length * (∫ q, f [] q * star (g (u.reverse ++ v) q) ∂nu) := by
  intro u
  induction u with
  | nil => simp
  | cons i u ih =>
    intro v
    calc
      _ = -(∫ q, f u q * star (g (i :: v) q) ∂nu) :=
        normOnePairingIntegrationByParts hG (c i) (hc i) (f u) (g v) (f (i :: u)) (g (i :: v))
          (hint u v) (hint (i :: u) v) (hint u (i :: v)) (hf i u) (hg i v)
      _ = _ := by
        rw [ih (i :: v), List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append, pow_succ]
        ring

end AdelicGroupPoints
end Langlands.Global
