import Langlands.Covering.KazhdanPatterson.KPEisensteinChamberGluing
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Covering.GenuineBorelIwasawaHeight

/-! # Linearity of the deformed Borel Eisenstein series on the convergence chamber -/

noncomputable section

universe u w

open Filter NumberField Topology
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open Langlands.NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

/-- Every diagonal regularity threshold admits a parameter. -/
theorem nonempty_setOf_isKPRegularParameter (r : ℕ) (R : ℝ) :
    {ν : Fin r → ℂ | IsKPRegularParameter R ν}.Nonempty := by
  let a := max R 0 + 1
  refine ⟨fun i => (-(i.val : ℝ) * a : ℝ), fun i j hj => ?_⟩
  have hij : (j.val : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast hj
  simp only [Complex.ofReal_re]
  rw [hij]
  dsimp [a]
  linarith [le_max_left R 0]

/-- A sufficiently regular diagonal deformation has dominant total real exponent. -/
theorem exists_isKPEisensteinDominant_add_re {r : ℕ} (l : Fin r → ℝ) :
    ∃ R : ℝ, ∀ ν : Fin r → ℂ, IsKPRegularParameter R ν →
      IsKPEisensteinDominant (fun i => l i + (ν i).re) := by
  let A := ∑ i, |l i|
  have hA (i : Fin r) : |l i| ≤ A :=
    Finset.single_le_sum (f := fun i => |l i|) (fun j _ => abs_nonneg (l j)) (Finset.mem_univ i)
  refine ⟨1 + 2 * A, fun ν hν i j hij => ?_⟩
  linarith [hν i j hij, hA i, hA j, neg_abs_le (l i), le_abs_self (l j)]

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "B" => BlockShape.singletons r

private theorem iwasawaNorm_pos (x : AdelicGL K r) (i : Fin r) :
    0 < (((iwasawaNorm K r i x : ℝ≥0ˣ) : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm K r i x).ne_zero)

private theorem norm_borelIwasawaHeightCharacter (ν : Fin r → ℂ) (x : AdelicGL K r) :
    ‖borelIwasawaHeightCharacter ν x‖ = iwasawaWeight K r (fun i => (ν i).re) x := by
  rw [borelIwasawaHeightCharacter, Complex.norm_exp, Complex.re_sum, Real.exp_sum, iwasawaWeight]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Complex.re_ofReal_mul, Real.rpow_def_of_pos (iwasawaNorm_pos x i)]

private theorem flatBorelFamily_hasKPEisensteinSphericalBound {f : E → ℂ} {l : Fin r → ℝ}
    (h : HasKPEisensteinSphericalBound D l f) (ν : Fin r → ℂ) :
    HasKPEisensteinSphericalBound D (fun i => l i + (ν i).re) (flatBorelFamily p f ν) := by
  obtain ⟨M, hM, hf⟩ := h
  refine ⟨M, hM, fun g => ?_⟩
  let W := iwasawaWeight K r
  let a (i : Fin r) := (ν i).re
  let b (i : Fin r) := l i + borelRho r i
  have hW : W a (p g) * W b (p g) = W (fun i => l i + (ν i).re + borelRho r i) (p g) := by
    simp only [W, iwasawaWeight, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_add (iwasawaNorm_pos (p g) i)]
    congr 1
    dsimp [a, b]
    ring
  rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, norm_mul, norm_borelIwasawaHeightCharacter]
  change W a (p g) * ‖f g‖ ≤ M * W _ (p g)
  calc
    _ ≤ W a (p g) * (M * W b (p g)) :=
      mul_le_mul_of_nonneg_left (hf g) (iwasawaWeight_pos K r a (p g)).le
    _ = _ := by rw [← hW]; ring

variable (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

private theorem summable_kpFlatEisensteinSeries_terms
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re))
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω) (g : E) :
    Summable fun q : RationalParabolicCosets K B => flatBorelFamily p f ν (σ (Quotient.out q) * g) := by
  let := D.adelicTopology
  have hbound := kpEisensteinSection_exists_norm_le_iwasawaWeight D hpowers hOpen hπ c σ hσ hω hl hf
  obtain ⟨a, ha, hag⟩ := exists_kpEisensteinSummableMajorant_of_sphericalBound
    D hOpen hπ σ hσ hν (flatBorelFamily_hasKPEisensteinSphericalBound D hbound ν)
      {g} isCompact_singleton
  exact (ha.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => hag q g (Set.mem_singleton g))).of_norm

/-- The flat-section Eisenstein sum is linear on the KP section space whenever the
real inducing exponent plus the real deformation parameter lies in the strict chamber. -/
def kpFlatEisensteinSeriesLinear
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (ν : Fin r → ℂ) (hν : IsKPEisensteinDominant (fun i => l i + (ν i).re)) :
    kpEisensteinSections D c σ hOpen hπ hpowers hσ ω →ₗ[ℂ] (E → ℂ) where
  toFun f := kpEisensteinSeries D σ (flatBorelFamily p f.val ν)
  map_add' f g := by
    funext x
    have hadd (y : E) :
        flatBorelFamily p (f + g).val ν y =
          flatBorelFamily p f.val ν y + flatBorelFamily p g.val ν y := by
      simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, Submodule.coe_add, Pi.add_apply, mul_add]
    change (∑' q : RationalParabolicCosets K B, flatBorelFamily p (f + g).val ν
      (σ (Quotient.out q) * x)) = (∑' q : RationalParabolicCosets K B, flatBorelFamily p f.val ν
        (σ (Quotient.out q) * x)) + ∑' q : RationalParabolicCosets K B, flatBorelFamily p g.val ν
        (σ (Quotient.out q) * x)
    simp_rw [hadd]
    exact (summable_kpFlatEisensteinSeries_terms D c σ hOpen hπ hpowers hσ hω hl ν hν f.property x).tsum_add
      (summable_kpFlatEisensteinSeries_terms D c σ hOpen hπ hpowers hσ hω hl ν hν g.property x)
  map_smul' z f := by
    funext x
    have hsmul (y : E) : flatBorelFamily p (z • f).val ν y = z * flatBorelFamily p f.val ν y := by
      simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    change (∑' q : RationalParabolicCosets K B, flatBorelFamily p (z • f).val ν
      (σ (Quotient.out q) * x)) = z * ∑' q : RationalParabolicCosets K B, flatBorelFamily p f.val ν
      (σ (Quotient.out q) * x)
    simp only [hsmul, tsum_mul_left]

end Langlands.KazhdanPatterson
