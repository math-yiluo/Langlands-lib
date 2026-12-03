import Langlands.Global.AdelicRelativeSplitIntegral
import Langlands.Global.AdelicLeviPairingExpansion
import Langlands.Global.AdelicWeakConstantTermComponentExtraction
import Langlands.Global.AdelicCharacteristicShellCoordinates

/-! # The split transform of a height-weighted norm-one Levi pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "p" => fam.p J
local notation "l" => fam.l J
local notation "a" => fam.a J
local notation "leviMap" => map F M G (l ≫ p)
local notation "B" => relativePositiveSubgroup (l ≫ p) a
local notation "rel" => fam.relativeSplitPoint J
local notation "relP" => fam.relativeParabolicSplitPoint J

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The norm-one Levi pairing of two inducing functions at a compact point. -/
def inducingLeviPairingAt (φ ψ : A → ℂ) (k : A) : ℂ :=
  fam.leviPairing J φ k (fun m => ψ (leviMap m * k))

private theorem map_relativeSplitPoint_here (b : B) :
    map F P G p (relP b) = rel b := by
  unfold relativeParabolicSplitPoint relativeSplitPoint
  rw [map_comp_apply_of_hom]

/-- On each Levi slice the positive relative component acts by the
half-modulus of the parabolic. -/
theorem splitComponentEquivariant_relativeLeviSlice
    {φ : A → ℂ} (hφ : IsSplitComponentEquivariant p l φ)
    (b : B) (m : AdelicGroupPoints F M) (k : A) :
    φ (leviMap m * (rel b * k)) = fam.halfModulus J (relP b) * φ (leviMap m * k) := by
  have hc : Commute (rel b) (leviMap m) := by
    unfold relativeSplitPoint
    exact (positivePointMap_commute F M (fam.A J) a
      (fam.isCompatible J).splitComponent.1.2 b.val m).map (leviMap)
  rw [← mul_assoc, ← hc.eq, mul_assoc, ← fam.map_relativeSplitPoint_here J b]
  exact fam.splitComponentEquivariant_apply J hφ (fam.relativeParabolicSplitPoint_mem J b) _

/-- On the split coordinate the two half-modulus factors multiply to the
square of the half-modulus. The norm-one Levi pairing itself is taken at the
compact point. -/
theorem conj_leviPairing_parameterTwist_splitProfile (hK : IsIwasawaCompact p K)
    {φ ψ : A → ℂ} (hφ : IsSplitComponentEquivariant p l φ)
    (hψ : IsSplitComponentEquivariant p l ψ) (lam : ComplexCharacterParameter F P)
    (profile : B → ℂ) (b : B) (k : K) :
    conj (fam.leviPairing J (hK.parameterTwist φ lam) (rel b * k.val)
      (fun m => ψ (leviMap m * (rel b * k.val)) * profile b)) =
      fam.halfModulus J (relP b) ^ 2 *
        (profile b * conj (parameterPower F P lam (relP b)) *
          conj (fam.inducingLeviPairingAt J φ ψ k.val)) := by
  let δ := fam.halfModulus J (relP b)
  have hδ : conj δ = δ := by simp only [δ, halfModulus_eq_sqrt, Complex.conj_ofReal]
  have hheight : hK.heightPower lam (rel b * k.val) = parameterPower F P lam (relP b) := by
    unfold IsIwasawaCompact.heightPower parameterPower
    rw [hK.height_eq k.property (by rw [fam.map_relativeSplitPoint_here J b])]
  have hpair : fam.leviPairing J φ (rel b * k.val)
      (fun m => ψ (leviMap m * (rel b * k.val)) * profile b) =
      δ ^ 2 * conj (profile b) * fam.inducingLeviPairingAt J φ ψ k.val := by
    unfold inducingLeviPairingAt leviPairing
    rw [← integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
    unfold leviPairingIntegrand
    dsimp only
    rw [fam.splitComponentEquivariant_relativeLeviSlice J hφ,
      fam.splitComponentEquivariant_relativeLeviSlice J hψ]
    simp only [map_mul, hδ, δ, pow_two]
    ring
  rw [fam.leviPairing_parameterTwist J hK, hheight, hpair]
  simp only [map_mul, map_pow, hδ, Complex.conj_conj, δ]
  ring

/-- The two half-modulus factors cancel the relative Iwasawa density. The
remaining scalar integral is the split transform of the height profile at
the conjugate parameter, multiplied by the norm-one Levi pairing. -/
theorem integral_conj_leviPairing_parameterTwist_splitProfile
    (hK : IsIwasawaCompact p K) (da : Measure B) [SFinite da]
    {φ ψ : A → ℂ} (hφ : IsSplitComponentEquivariant p l φ)
    (hψ : IsSplitComponentEquivariant p l ψ) (lam : ComplexCharacterParameter F P)
    (profile : B → ℂ) (k : K) :
    (∫ b, conj (fam.leviPairing J (hK.parameterTwist φ lam) (rel b * k.val)
        (fun m => ψ (leviMap m * (rel b * k.val)) * profile b))
        ∂(da.withDensity (relativePositiveDensity p l a))) =
      (∫ b, profile b * conj (parameterPower F P lam (relP b)) ∂da) *
        conj (fam.inducingLeviPairingAt J φ ψ k.val) := by
  simp_rw [fam.conj_leviPairing_parameterTwist_splitProfile J hK hφ hψ]
  have he := fam.integral_relativePositiveDensity_cancel J da univ (fun b =>
    profile b * conj (parameterPower F P lam (relP b)) * conj (fam.inducingLeviPairingAt J φ ψ k.val))
  simpa only [Measure.restrict_univ, integral_mul_const] using he

/-- Under joint integrability, compute the split transform inside the
spectral integral. This is the split integration for a single Weyl term
of the packet pairing. -/
theorem integral_spectral_leviPairing_parameterTwist_splitProfile
    (hK : IsIwasawaCompact p K) (da : Measure B) [SigmaFinite da]
    {X : Type*} [MeasurableSpace X] (dτ : Measure X) [SFinite dτ]
    (φ : X → A → ℂ) {ψ : A → ℂ} (hφ : ∀ t, IsSplitComponentEquivariant p l (φ t))
    (hψ : IsSplitComponentEquivariant p l ψ) (lam : X → ComplexCharacterParameter F P)
    (c : X → ℂ) (profile : B → ℂ) (k : K) :
    let dB := da.withDensity (relativePositiveDensity p l a)
    let L (b : B) (t : X) :=
      fam.leviPairing J (hK.parameterTwist (φ t) (lam t)) (rel b * k.val)
        (fun m => ψ (leviMap m * (rel b * k.val)) * profile b)
    Integrable (fun x : B × X => conj (c x.2 * L x.1 x.2)) (dB.prod dτ) →
    (∫ b, conj (∫ t, c t * L b t ∂dτ) ∂dB) =
      ∫ t, conj (c t) *
        ((∫ b, profile b * conj (parameterPower F P (lam t) (relP b)) ∂da) *
          conj (fam.inducingLeviPairingAt J (φ t) ψ k.val)) ∂dτ := by
  intro dB L h
  have : SigmaFinite dB := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top
  calc
    _ = ∫ b, ∫ t, conj (c t * L b t) ∂dτ ∂dB := by
      simp_rw [integral_conj]
    _ = ∫ t, ∫ b, conj (c t * L b t) ∂dB ∂dτ := integral_integral_swap h
    _ = _ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      have he := fam.integral_conj_leviPairing_parameterTwist_splitProfile J hK da
        (hφ t) hψ (lam t) profile k
      calc
        _ = conj (c t) * (∫ b, conj (L b t) ∂dB) := by
          simp only [map_mul, integral_const_mul]
        _ = _ := congrArg (conj (c t) * ·) he

end Langlands.Global.StandardParabolicFamily
