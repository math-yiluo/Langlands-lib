import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatOuterHolomorphy
import Langlands.Covering.KazhdanPatterson.KPNormalizedFlatInversionComparison
import Langlands.Covering.KazhdanPatterson.KPRestrictedUnipotentLift
import Langlands.Covering.GenuineBorelIntertwiningComposition

/-! # Length-additive products of normalized flat intertwining values -/

noncomputable section

open Filter MeasureTheory NumberField Set Topology
open scoped Classical Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global NormalizedIntertwiningOperator
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type*} [CommGroup A] [Finite A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  {hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)}
  {hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))}
  {hA : ∀ a : A, a ^ n = 1} {σ : RationalGL K r →* D.cocycle.Extension}
  {hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ}
  {ω : kpPowerCenterPreimage D c →* ℂˣ} {ε : A →* ℂˣ} {l : Fin r → ℝ}
  {N : Equiv.Perm (Fin r) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ}
  {χ : Fin r → Fin r → HeckeCharacter K} {Λ : Fin r → Fin r → ℂ → ℂ}

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

variable {μ : Measure (Adeles K)}

local notation "E" => D.cocycle.Extension
private local instance : TopologicalSpace E := D.adelicTopology
local notation "P" => kpNumberFieldAdelicProjection D
local notation "S" => kpEisensteinSections D c σ hOpen hπ hA hσ
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "V" => (Fin r → ℂ)
local notation "W" => Equiv.Perm (Fin r)
local notation "ωw" => kpEisensteinWeylCharacter D c σ hσ

private abbrev sourceStrip (n : ℕ) {r : ℕ} (l : Fin r → ℝ) : Set (Fin r → ℂ) :=
  {ν | ∀ i j : Fin r, i < j → (n : ℝ) * ((l j + (ν j).re) - (l i + (ν i).re)) < 1}

variable (hN : IsKPNormalizedIntertwiningFamily D c hOpen hπ hA σ hσ ε μ N)
  (hμ : IsCovolumeOneAdeleHaar μ)
  (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
  (hχ : ∀ i j, i ≠ j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
  (hχinv : ∀ i j, i ≠ j → χ j i = (χ i j)⁻¹)
  (hΛ : ∀ i j, i ≠ j → (χ i j).IsCompletedLFunction (Λ i j))

/-- In a length-additive product, the normalized product value is the normalized outer
integral of the inner value on the outer convergence domain at regular parameters. -/
def KPNormalizedFlatLengthAdditiveStatement : Prop :=
  have := ‹Finite A›;
  ∀ (a b : W), permutationInversionCount r (a * b) =
    permutationInversionCount r a + permutationInversionCount r b →
    ∀ {f : E → ℂ}, f ∈ S ω → ∀ {F : V → E → ℂ}, IsFlatBorelFamily P f F →
      (∀ ν ∈ sourceStrip n l, kpNormalizedFlatSection D N b F ν ∈ S (ωw b ω)) →
      ∀ ν ∈ kpNormalizedFlatOuterConvergenceSet n l a b,
        IsKPIntertwiningNormalizationRegular n Λ ν → ∀ g : E,
        N (a * b) (F ν) g =
          kpIntertwiningNormalizationFactor n (fun i j => Λ (b⁻¹ i) (b⁻¹ j)) a
              (kpWeylParameter b ν) *
            borelIntertwiningIntegral U μ a (N b (F ν)) g

set_option maxHeartbeats 1500000 in
include hN hμ hω hl hχ hχinv hΛ in
theorem IsKPNormalizedIntertwiningFamily.eq_factor_mul_outer_integral_of_length_additive :
    KPNormalizedFlatLengthAdditiveStatement (D := D) (c := c) (hOpen := hOpen)
      (hπ := hπ) (hA := hA) (hσ := hσ) (ω := ω) (l := l) (N := N) (Λ := Λ) (μ := μ) := by
  intro a b hlen f hf F hF hsec ν hν hreg g
  have := hμ.1
  let C := kpNormalizedFlatOuterConvergenceSet n l a b
  let Λb (i j : Fin r) := Λ (b⁻¹ i) (b⁻¹ j)
  let χb (i j : Fin r) := χ (b⁻¹ i) (b⁻¹ j)
  have hΛb (i j : Fin r) (hij : i ≠ j) : (χb i j).IsCompletedLFunction (Λb i j) :=
    hΛ _ _ ((b⁻¹).injective.ne hij)
  let B : V ≃L[ℂ] V :=
    { toLinearEquiv :=
        { (kpWeylParameterHomeomorph b).toEquiv with
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      continuous_toFun := (kpWeylParameterHomeomorph b).continuous
      continuous_invFun := (kpWeylParameterHomeomorph b).symm.continuous }
  have hregB (z : V) :
      IsKPIntertwiningNormalizationRegular n Λb (B z) ↔
        IsKPIntertwiningNormalizationRegular n Λ z := by
    constructor
    · intro hz i j hij
      change IsKPIntertwiningNormalizationRegular n Λb (kpWeylParameter b z) at hz
      have h := hz (b i) (b j) (b.injective.ne hij)
      simpa only [Λb, kpWeylParameter, Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h
    · exact fun hz i j hij => hz _ _ ((b⁻¹).injective.ne hij)
  have hdomC : kpEisensteinConvergenceSet l ⊆ C := by
    intro z hz
    refine ⟨mem_strip_of_dominant n hz, fun p hp => ?_⟩
    have hmap : (b⁻¹ p.1, b⁻¹ p.2) ∈ permutationInversions r (a * b) := by
      rw [(permutationInversions_mul_of_length_additive a b hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨p, hp, rfl⟩)
    exact IsKPEisensteinDominant.one_lt_sub hz
      ((mem_permutationInversions_iff r (a * b) _).mp hmap).1
  have hNhol := (hN.differentiableOn_flatValue hω hl hχ hχinv hΛ (a * b) hf hF g).mono
    (inter_subset_left : C ⊆ sourceStrip n l)
  have hOuter := (hN.flatOuterHolomorphy hμ hω hl hχ hχinv hΛ a b hf hF hsec g).2
  have hR := (isMeromorphicOn_kpIntertwiningNormalizationFactor (n := n) hΛb a)
    |>.comp_continuousLinearEquiv B
  refine eq_mul_of_differentiableOn_of_isMeromorphicOn
    (isOpen_kpNormalizedFlatOuterConvergenceSet n l a b)
    (convex_kpNormalizedFlatOuterConvergenceSet n l a b).isPreconnected hNhol hOuter hR
    (hdomC (dominant_basePoint l)) ?_ ν hν ((hregB ν).mpr hreg)
  filter_upwards [eventually_dominant (dominant_basePoint l)] with z hz _ hzreg
  have hzreg' := (hregB z).mp hzreg
  have hint : Integrable (borelIntertwiningIntegrand U (a * b) (F z) g) (Measure.pi fun _ => μ) := by
    rw [hF.eq_flatBorelFamily]
    exact integrable_borelIntertwiningIntegrand_flatBorelFamily_of_inversions
      D hOpen hπ hA σ hσ μ hμ hf.1.1
      (kpEisensteinSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ hω hl hf)
      (a * b) g (kpEisensteinConvergenceSet_subset_inversionConvergence (a * b) l hz)
  have hcompose := borelIntertwiningIntegral_mul_of_add U (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_ker_le_center D)
    (fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z (MonoidHom.mem_ker.mp hz))
    (kpRestrictedUpperUnipotentLift D hA) (isCompatibleBorelLift_kpRestrictedUpperUnipotentLift D hA U)
    μ hlen (F z) g hint
  have hb : N b (F z) = fun e => kpIntertwiningNormalizationFactor n Λ b z *
      borelIntertwiningIntegral U μ b (F z) e :=
    funext (hN.eq_factor_mul_integral hω hl hχ hχinv hΛ b hf hF hz hzreg')
  change N (a * b) (F z) g =
    kpIntertwiningNormalizationFactor n Λb a (kpWeylParameter b z) *
      borelIntertwiningIntegral U μ a (N b (F z)) g
  rw [hN.eq_factor_mul_integral hω hl hχ hχinv hΛ (a * b) hf hF hz hzreg' g,
    hcompose, kpIntertwiningNormalizationScalarCocycle n Λ a b z hzreg', hb]
  simp only [borelIntertwiningIntegral, borelIntertwiningIntegrand, integral_const_mul]
  let Rb := kpIntertwiningNormalizationFactor n Λ b z
  let Ra := kpIntertwiningNormalizationFactor n Λb a (kpWeylParameter b z)
  let I := borelIntertwiningIntegral U μ a (borelIntertwiningIntegral U μ b (F z)) g
  exact (mul_assoc Rb Ra I).trans (mul_left_comm Rb Ra I)

end Langlands.KazhdanPatterson
