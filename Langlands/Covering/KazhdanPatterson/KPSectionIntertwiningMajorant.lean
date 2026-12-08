import Langlands.Covering.GenuineBorelEisensteinUnfolding
import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries
import Langlands.Global.AdelicGLIwasawaSummability
import Langlands.Global.AdelicGLTopology

/-!
# A spherical majorant for the Eisenstein section average

The positive Iwasawa weight of exponent `l + ρ` is integrable on each Weyl
unipotent orbit in the open convergence chamber. This follows by applying
the Borel unfolding formula to the weight on the linear group. Its pullback
has the same intertwining integrand on the cover.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open Langlands.Global.PrimitiveAdelicHeight
open _root_.MeasureTheory NumberField
open scoped NNReal

universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

private local instance : MeasurableSpace (Adeles K) := borel _

/-- The positive Iwasawa weight with exponent `l + ρ`, valued in `ℂ` for
use in the Borel intertwining integrals. -/
def kpEisensteinSphericalWeight (l : Fin r → ℝ) (g : AdelicGL K r) : ℂ :=
  (iwasawaWeight K r (fun i => l i + borelRho r i) g : ℂ)

private theorem kpEisensteinSphericalWeight_eq_height (l : Fin r → ℝ) (g : AdelicGL K r) :
    kpEisensteinSphericalWeight l g =
      borelIwasawaHeightCharacter (fun i => (l i + borelRho r i : ℝ)) g := by
  rw [kpEisensteinSphericalWeight, iwasawaWeight_eq_exp_sum, Complex.ofReal_exp]
  unfold borelIwasawaHeightCharacter
  congr 1
  push_cast
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem kpEisensteinSphericalWeight_unipotent_mul (l : Fin r → ℝ)
    (x : upperUnipotent r (Adeles K)) (g : AdelicGL K r) :
    kpEisensteinSphericalWeight l (x.val * g) = kpEisensteinSphericalWeight l g := by
  let b : upperTriangularSubgroup r (Adeles K) := ⟨x.val, x.2.1⟩
  have hdiag (i : Fin r) : upperTriangularDiagonal K r b i = 1 :=
    Units.ext (x.2.2 i)
  have hnorm (i : Fin r) : upperTriangularNorm K r i b = 1 := by
    change IdeleAbsoluteValue.full K (upperTriangularDiagonal K r b i) = 1
    rw [hdiag, map_one]
  change ((iwasawaWeight K r _ (b.val * g) : ℝ) : ℂ) = _
  rw [iwasawaWeight_mul_left]
  simp only [hnorm, Units.val_one, NNReal.coe_one, Real.one_rpow, Finset.prod_const_one, one_mul,
    kpEisensteinSphericalWeight]

/-- For a dominant exponent, the spherical weight has an integrable
intertwining integrand on the linear group. -/
theorem integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight
    [CompactSpace (AdeleQuotient K)] (l : Fin r → ℝ) (hl : IsKPEisensteinDominant l)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (w : Equiv.Perm (Fin r)) (g : AdelicGL K r) :
    Integrable (borelIntertwiningIntegrand (UnipotentLiftFamily.identity K r) w
      (kpEisensteinSphericalWeight l) g) (Measure.pi fun _ => μ) := by
  let s := AdelicGL.rational K r
  let L := (upperUnipotent r (Adeles K)).subtype
  let U := UnipotentLiftFamily.identity K r
  let W := kpEisensteinSphericalWeight (K := K) l
  have hW : Continuous W := Complex.continuous_ofReal.comp (continuous_iwasawaWeight K r _)
  have hrat (γ : RationalGL K r) (hγ : γ ∈ (BlockShape.singletons r).parabolic K)
      (e : AdelicGL K r) : W (s γ * e) = W e := by
    dsimp only [W]
    rw [kpEisensteinSphericalWeight_eq_height, kpEisensteinSphericalWeight_eq_height]
    exact borelIwasawaHeightCharacter_rational_mul _ e hγ
  have hmaj : HasSummableBorelMajorants s W := by
    intro C hC
    let a (i : Fin r) := l i + borelRho r i
    obtain ⟨M, _, hM⟩ := exists_iwasawaWeight_mul_le_of_isCompact K r a hC
    refine ⟨fun γ => M * iwasawaWeight K r a (s (Quotient.out γ)),
      (adelicBorelWeight_summable K r l hl).mul_left M, ?_⟩
    intro γ e he
    change ‖(iwasawaWeight K r a (s (Quotient.out γ) * e) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (iwasawaWeight_pos K r _ _)]
    exact hM _ e he
  have hcent : (MonoidHom.id (AdelicGL K r)).ker ≤ Subgroup.center (AdelicGL K r) := by
    rw [MonoidHom.ker_id]
    exact bot_le
  have hpow : ∀ z ∈ (MonoidHom.id (AdelicGL K r)).ker, z ^ 1 = 1 := by
    simp [MonoidHom.ker_id]
  exact (borelConstantTerm_genuineEisensteinSeries U L W hW μ hμ
    (fun _ _ => rfl) continuous_subtype_val (fun _ => rfl) hrat hmaj Nat.one_pos hcent hpow
    (fun _ => rfl) (fun h X => kpEisensteinSphericalWeight_unipotent_mul l
      ⟨_, blockUnipotent_mem_upperUnipotent h (Multiplicative.toAdd X)⟩) g).1 w

/-- The positive spherical weight has an integrable intertwining integrand
after pullback along a projection with a compatible unipotent lift. -/
theorem integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_comp
    [CompactSpace (AdeleQuotient K)] {E : Type v} [Group E] [TopologicalSpace E]
    {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
    (L : upperUnipotent r (Adeles K) →* E) (hL : IsCompatibleBorelLift U L)
    (hpL : ∀ x, p (L x) = x.val)
    (l : Fin r → ℝ) (hl : IsKPEisensteinDominant l)
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (w : Equiv.Perm (Fin r)) (g : E) :
    Integrable (borelIntertwiningIntegrand U w (kpEisensteinSphericalWeight l ∘ p) g)
      (Measure.pi fun _ => μ) := by
  convert integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight l hl μ hμ w (p g)
    using 1
  funext Y
  simp only [borelIntertwiningIntegrand, Function.comp_apply, map_mul, map_inv, U.map_rational,
    borelUnipotentLift_eq_compatible U L hL, hpL,
    borelUnipotentLift_eq_compatible (UnipotentLiftFamily.identity K r)
      (upperUnipotent r (Adeles K)).subtype (fun _ _ => rfl)]
  rfl

end Langlands.KazhdanPatterson
