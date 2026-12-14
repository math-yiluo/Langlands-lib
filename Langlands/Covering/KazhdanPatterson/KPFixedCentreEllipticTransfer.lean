import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceTransfer
import Langlands.Covering.KazhdanPatterson.KPFixedCentreInterpolation
import Langlands.Covering.KazhdanPatterson.KPEllipticStarNonvanishing
import Langlands.Covering.KazhdanPatterson.KPRegularStarSupport

/-! # Simultaneous trace transfer to the elliptic power locus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands HarmonicAnalysis MeasureTheory
open Classification (HasScalarCharacter)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open private kp_elliptic_finsum from Langlands.Covering.KazhdanPatterson.KPEllipticPowerFibre

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "G" => GeneralLinear r F

/-- The part of the cover projecting to actual regular elliptic powers. -/
def kpEllipticPowerLocus (σ : CentralTwoCocycle G (rootsOfUnity n F)) : Set σ.Extension :=
  {z | IsRegularElliptic (projection σ z) ∧ ∃ x : G, projection σ z = x ^ n}

variable [CharZero F] [NeZero n] (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
local notation "σ" => κ.pointwiseMul (determinantTwist H c)

set_option maxHeartbeats 2400000 in
/-- Transfer a test with vanishing regular nonelliptic orbital integrals to a
single test over elliptic powers, preserving all traces in a finite family
of lifts whose ordinary scalar actions are trivial on the roots of unity. -/
theorem exists_kpEllipticPowerTest (hr : 0 < r)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (hτ : ∀ t u : Fin r → Fˣ, (σ) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (D : LocalSplitData (projection σ)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace (σ).Extension := borel _
    haveI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (ν : Measure (σ).Extension) [ν.IsHaarMeasure],
    ∀ (μ : Measure G) [μ.IsHaarMeasure] {I : Type} [Fintype I] {V W : I → Type}
      [∀ i : I, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
      (πt : ∀ i, Representation ℂ (σ).Extension (V i)) (π : ∀ i, Representation ℂ G (W i))
      (hat : ∀ i, IsAdmissible (πt i)) (ha : ∀ i, IsAdmissible (π i)),
      (∀ i, IsKPCharacterLift hn κ H c D ε (πt i) (π i)) →
      (∀ i, ∃ ω : Fˣ →* ℂˣ, HasScalarCharacter (π i) GeneralLinear.scalar ω ∧
        ∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ f : SchwartzBruhat G, HasVanishingNonEllipticOrbitalIntegrals f →
      ∃ g : SchwartzBruhat (σ).Extension, Function.support g ⊆ kpEllipticPowerLocus σ ∧
        ∀ i, Character.distribution ν (πt i) (hat i) g = Character.distribution μ (π i) (ha i) f := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro ν _ μ _ I _ V W _ _ _ _ πt π hat ha hl hs f hf
  let Θ := fun i => Character.distribution μ (π i) (ha i)
  let Φ := fun i => Character.distribution ν (πt i) (hat i)
  have tr : HasKPLocalTraceTransfer μ ν Θ Φ {x | IsRegularElliptic x} (kpEllipticPowerLocus σ) := by
    intro x hx U hU hxu
    obtain ⟨y, ⟨hy, hyu⟩, hp⟩ := exists_kp_elliptic_pow_mem (n := n) hx
      ((isOpen_regularElliptic F r).inter hU) ⟨hx, hxu⟩
    let d := ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ) * n *
      (kpWeylDiscriminantFactor y : ℂ) / (kpWeylDiscriminantFactor (y ^ n) : ℂ)
    refine ⟨y, hyu, kpTwistedStarMap hn κ H c y, ?_, d, ?_, ?_⟩
    · rw [mem_interior_iff_mem_nhds, ← kpRegularStarOpen hn κ H c D y hp.1, Filter.mem_map]
      apply Filter.mem_of_superset ((isOpen_regularElliptic F r).preimage
        (continuous_id.pow n) |>.mem_nhds (show IsRegularElliptic (y ^ n) from hp))
      intro t ht
      change IsRegularElliptic (projection σ (kpTwistedStarMap hn κ H c t)) ∧ _
      simp only [projection_kpTwistedStarMap]
      exact ⟨ht, t, rfl⟩
    · exact div_ne_zero (mul_ne_zero (mul_ne_zero
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr (kpCharacterLiftConstant_pos F r n c).ne'))
        (Nat.cast_ne_zero.mpr (NeZero.ne n))) (kpWeylFactor_regular hy.1).1)
        (kpWeylFactor_regular hp.1).1
    have hratio (t : G) (ht : t ^ n = y ^ n) : kpTwistedStarLiftRatio hn κ H c y t = 1 := by
      obtain ⟨z, rfl⟩ := (kp_elliptic_pow_eq_iff hζ hp t).mp ht
      rw [kpTwistedStarLiftRatio, kpStar_scalar_root hζ hn (fun z => Subtype.ext z.property)
        κ H c hH hτ y hp.1 z, mul_inv_cancel]
      rfl
    have hval (i : I) : ∃ a : ℂ, HasLocalValue μ (Θ i) y a ∧
        HasLocalValue ν (Φ i) (kpTwistedStarMap hn κ H c y) (d * a) := by
      obtain ⟨ω, hact, hω⟩ := hs i
      obtain ⟨_, _, hrel⟩ := (hl i).2.2.2
      obtain ⟨a, b, hat', hb, he⟩ := hrel y hp.1
      refine ⟨b y, hb _ rfl μ, ?_⟩
      rw [kp_elliptic_finsum hζ hr hp _] at he
      · rw [hratio _ rfl, map_one, Units.val_one, mul_one] at he
        have hd := (kpWeylFactor_regular hp.1).1
        have heq : d * b y = a := by
          unfold d
          rw [div_mul_eq_mul_div, div_eq_iff hd, mul_comm a, he]
          ring
        rw [heq]
        exact hat' ν
      · intro z
        have hz := hasCharacterValue_mul_left_of_scalar (hb _ rfl) (hact z.val)
        rw [hω z, Units.val_one, one_mul] at hz
        have ht := (kp_elliptic_pow_eq_iff hζ hp _).mpr ⟨z, rfl⟩
        rw [hratio _ ht, hratio _ rfl, (hb _ ht).unique hz]
        simp only [kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]
    choose a ha₁ ha₂ using hval
    exact ⟨a, ha₁, ha₂⟩
  have hi := fun i => (hl i).2.2.1
  obtain ⟨g, hg, he⟩ := exists_kpEllipticTest_sameTraces hr μ π ha hi hf
  obtain ⟨gt, hgt, het⟩ := tr.exists_test μ ν Θ Φ _ _ (by
    intro x hx i
    obtain ⟨a, h⟩ := ordinaryRegularSemisimpleCharacterValues_charZero F r (π i) (ha i) (hi i) x hx.1
    exact ⟨a, h μ⟩) g (fun x hx => hg x hx)
  exact ⟨gt, hgt, fun i => (het i).trans (he i)⟩

end Langlands.KazhdanPatterson
