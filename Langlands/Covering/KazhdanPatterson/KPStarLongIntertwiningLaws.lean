import Langlands.Covering.KazhdanPatterson.KPIntertwiningFiniteLevel
import Langlands.Covering.KazhdanPatterson.KPSectionWeylConjugation
import Langlands.Covering.KazhdanPatterson.KPLongIntertwiningAnalyticGluing

/-! # Equivariance and finite level of the holomorphic star comparison -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField KTheory
open Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "G" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
private local instance : TopologicalSpace G := D.adelicTopology
private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩

set_option maxHeartbeats 600000 in
/-- The height-normalized intertwiner transports the inducing law to the Weyl-conjugate
torus subgroup and character. -/
theorem isBorelInducedLaw_kpNormalizedIntertwining_of_weyl
    (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (w : Equiv.Perm (Fin r))
    {H H' : Subgroup G} (hT : H ≤ kpAdelicTorusPreimage D)
    (hT' : H' ≤ kpAdelicTorusPreimage D)
    {ω : H →* ℂˣ} {ω' : H' →* ℂˣ}
    (hconj : ∀ h' : H', ∃ h : H,
      (σ (GroupScheme.GeneralLinear.permGL K w))⁻¹ * (h' : G) *
        σ (GroupScheme.GeneralLinear.permGL K w) = h ∧ ω' h' = ω h)
    {f : G → ℂ}
    (hf : IsBorelInducedLaw p U H (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω f)
    (ν : Fin r → ℂ) :
    IsBorelInducedLaw p U H' (hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω'
      (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily p f ν) ν) := by
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have := hμ.1
  let hB := hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  let hB' := hT'.trans (kpAdelicTorusPreimage_le_borelPreimage D)
  have hTor : H ≤ borelTorusPreimage p := hT
  have hTor' : H' ≤ borelTorusPreimage p := hT'
  let ν' : Fin r → ℂ := fun i => ν (w⁻¹ i)
  let F := flatBorelFamily p f ν
  let χ := ω * borelTorusTwist hTor ν
  let χ' := ω' * borelTorusTwist hTor' ν'
  let I := borelIntertwiningIntegral U μ w
  have hF : IsBorelInducedLaw p U H hB χ F :=
    isBorelInducedLaw_of_isFlatBorelFamily U hB hTor hf (isFlatBorelFamily_flatBorelFamily p f) ν
  have hn := NeZero.pos n
  have hcent := kpNumberFieldAdelicProjection_ker_le_center D
  have hp := kpNumberFieldAdelicProjection_ker_pow D hA
  have hs := kpNumberFieldAdelicProjection_surjective D
  let L := (borelUnipotentSplitting hcent hp hn hs).val
  have hL : IsCompatibleBorelLift U L := isCompatibleBorelLift_splitting U hn hcent hp hs
  have hI : IsBorelInducedLaw p U H' hB' χ' (I F) := by
    refine ⟨fun h' g => ?_, fun h y g => ?_⟩
    · obtain ⟨h, hc, hω⟩ := hconj h'
      obtain ⟨t, ht⟩ := mem_borelTorusPreimage_iff.mp (hTor' h'.2)
      have hth : p h = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K) (t ∘ w) := by
        rw [← hc, map_mul, map_mul, map_inv, UnipotentLiftFamily.map_permGL U w, ht,
          permGL_inv_mul_diagonalMatrixUnits_mul]
      have hχ : χ' h' = χ h := by
        apply Units.ext
        dsimp only [χ', χ, MonoidHom.mul_apply, Units.val_mul]
        rw [hω, borelTorusTwist_apply hTor' ν' ht, borelTorusTwist_apply hTor ν hth,
          borelHeightCharacter_comp_perm]
      have hcancel : (fun z => (kpSectionFactor p H hB χ h)⁻¹ * F (h * z)) = F := by
        funext z
        rw [hF.1 h z]
        change (kpSectionFactor p H hB χ h)⁻¹ * (kpSectionFactor p H hB χ h * F z) = F z
        rw [← mul_assoc,
          inv_mul_cancel₀ (kpSectionFactor_ne_zero p H hB χ h), one_mul]
      have he := borelIntertwiningIntegral_comp_mul_left_sectionFactor_inv U hn hcent hp L hL μ w F
        (hB := hB) (hB' := hB') hTor' h h' hc hχ g
      change I (fun z => (kpSectionFactor p H hB χ h)⁻¹ * F (h * z)) g =
        (kpSectionFactor p H' hB' χ' h')⁻¹ * I F (h' * g) at he
      rw [hcancel] at he
      change I F (h' * g) = kpSectionFactor p H' hB' χ' h' * I F g
      rw [he, ← mul_assoc, mul_inv_cancel₀ (kpSectionFactor_ne_zero p H' hB' χ' h'), one_mul]
    · exact borelIntertwiningIntegral_unipotentLift_mul U hn hcent hp L hL μ w F hF.2 h y g
  exact isBorelInducedLaw_flatBorelFamily_neg U hB' hTor' hI

set_option maxHeartbeats 500000 in
/-- The normalized flat intertwining integrals share a right level for all parameters. -/
theorem kpNormalizedIntertwining_uniform_right_level
    (μ : Measure (Adeles K)) (w : Equiv.Perm (Fin r))
    {f : G → ℂ} (hf : HasFiniteLevel p f) :
    ∀ᶠ y in 𝓝 (1 : G), AdelicGL.infinite K r (p y) = 1 →
      ∀ ν : Fin r → ℂ, ∀ g,
        kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily p f ν) ν (g * y) =
          kpNormalizedIntertwining D hOpen hπ hA σ hσ μ w (flatBorelFamily p f ν) ν g := by
  have hp := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  filter_upwards [hf, eventually_mem_standardCompact hp] with y hy hk hinf ν g
  have hf' : (fun x => f (x * y)) = f := funext (hy hinf)
  have hF := flatBorelFamily_comp_right_of_mem_standardCompact p ν f (hk hinf)
  rw [hf'] at hF
  let I := borelIntertwiningIntegral U μ w (flatBorelFamily p f ν)
  have hI : (fun x => I (x * y)) = I := by
    funext x
    change borelIntertwiningIntegral U μ w (flatBorelFamily p f ν) (x * y) =
      borelIntertwiningIntegral U μ w (flatBorelFamily p f ν) x
    rw [← borelIntertwiningIntegral_comp_right, ← hF]
  have he := flatBorelFamily_comp_right_of_mem_standardCompact p (-fun i => ν (w⁻¹ i)) I (hk hinf)
  rw [hI] at he
  exact (congrFun he g).symm

/-- A holomorphic completed comparison inherits any pointwise linear symmetry of the
normalized integral on the common comparison region. -/
theorem eqOn_kpLongIntertwiningGlobalFactor_of_law
    {X : Type*} {l : Fin r → ℝ} (hl : StrictAnti l) (n : ℕ) [NeZero n] (B : ℝ)
    {E M : X → (Fin r → ℂ) → ℂ} {L₀ L₁ : (Fin r → ℂ) → ℂ}
    (hE : ∀ g, DifferentiableOn ℂ (E g) (kpExceptionalIntertwiningChamber l))
    (hcomp : ∀ ν ∈ kpLongIntertwiningComparisonSet l n B,
      L₀ ν ≠ 0 ∧ ∀ g, L₁ ν * M g ν = L₀ ν * E g ν)
    (x y : X) (z : ℂ)
    (hM : ∀ ν ∈ kpLongIntertwiningComparisonSet l n B, M x ν = z * M y ν) :
    EqOn (E x) (fun ν => z * E y ν) (kpExceptionalIntertwiningChamber l) := by
  have hd : DifferentiableOn ℂ (fun ν => z * E y ν) (kpExceptionalIntertwiningChamber l) :=
    (hE y).const_mul z
  apply eqOn_kpExceptionalIntertwiningChamber_of_comparison hl n B (hE x) hd
  intro ν hν
  change E x ν = z * E y ν
  obtain ⟨h₀, he⟩ := hcomp ν hν
  apply mul_left_cancel₀ h₀
  rw [← he x, hM ν hν, mul_left_comm, he y]
  exact mul_left_comm _ _ _

end Langlands.KazhdanPatterson
