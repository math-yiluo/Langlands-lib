import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Langlands.Representation.RealReductive.SplitComponentWeightCharacters
import Mathlib.Topology.Instances.RealVectorSpace

/-! # Continuous characters and the zero group -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.LinearLieGroup Langlands.Shimura
open scoped Topology

open private regularTrace_mul_comm from Langlands.Representation.RealReductive.IwasawaLieAlgebra

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section CharacterLog

variable {G : Type v} [Group G]

/-- The real logarithm of the absolute value of a real character. -/
def characterLog (χ : G →* ℝˣ) (g : G) : ℝ := Real.log (χ g : ℝ)

theorem characterLog_eq_zero_iff (χ : G →* ℝˣ) (g : G) :
    characterLog χ g = 0 ↔ |(χ g : ℝ)| = 1 := by
  rw [characterLog, ← Real.log_abs, Real.log_eq_zero]
  have h := abs_pos.mpr (χ g).ne_zero
  refine ⟨?_, fun he => Or.inr (Or.inl he)⟩
  rintro (he | he | he)
  · linarith
  · exact he
  · linarith

@[simp] theorem characterLog_one (χ : G →* ℝˣ) : characterLog χ 1 = 0 := by
  simp [characterLog]

theorem characterLog_mul (χ : G →* ℝˣ) (g h : G) :
    characterLog χ (g * h) = characterLog χ g + characterLog χ h := by
  simp only [characterLog, map_mul, Units.val_mul]
  exact Real.log_mul (χ g).ne_zero (χ h).ne_zero

theorem characterLog_inv (χ : G →* ℝˣ) (g : G) :
    characterLog χ g⁻¹ = - characterLog χ g := by
  simp [characterLog, Real.log_inv]

private theorem characterLog_pow (χ : G →* ℝˣ) (g : G) (n : ℕ) :
    characterLog χ (g ^ n) = (n : ℝ) * characterLog χ g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, characterLog_mul, ih, Nat.cast_succ, add_mul, one_mul]

variable [TopologicalSpace G]

theorem continuous_characterLog (χ : G →* ℝˣ) (hχ : Continuous χ) :
    Continuous (characterLog χ) := by
  have h : Continuous fun g => (χ g : ℝ) := Units.continuous_val.comp hχ
  refine continuous_iff_continuousAt.mpr fun g => ?_
  exact (Real.continuousAt_log (χ g).ne_zero).comp (f := fun a : G => (χ a : ℝ)) h.continuousAt

private theorem characterLog_eq_zero_on_compact (χ : G →* ℝˣ) (hχ : Continuous χ)
    {K : Subgroup G} (hK : IsCompact (K : Set G)) {g : G} (hg : g ∈ K) :
    characterLog χ g = 0 := by
  obtain ⟨k, hk, hmax⟩ := hK.exists_isMaxOn ⟨1, K.one_mem⟩
    (continuous_characterLog χ hχ).continuousOn
  have hle (a : G) (ha : a ∈ K) : characterLog χ a ≤ characterLog χ k := hmax ha
  have hk₀ : characterLog χ k ≤ 0 := by
    have h := hle _ (K.mul_mem hk hk)
    rw [characterLog_mul] at h
    linarith
  have h₁ := (hle _ hg).trans hk₀
  have h₂ := (hle _ (K.inv_mem hg)).trans hk₀
  rw [characterLog_inv] at h₂
  linarith

end CharacterLog

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem characterLog_exp_smul (χ : G →* ℝˣ) (hχ : Continuous χ)
    (X : R.lieAlgebra) (t : ℝ) :
    characterLog χ (R.exp (t • X)) = t * characterLog χ (R.exp X) := by
  let μ : ℝ →+ ℝ :=
    { toFun := fun s => characterLog χ (R.exp (s • X))
      map_zero' := by simp
      map_add' := fun a b => by
        have h : Commute ((a • X : R.lieAlgebra) : 𝔸) ((b • X : R.lieAlgebra) : 𝔸) :=
          ((Commute.refl (X : 𝔸)).smul_left a).smul_right b
        rw [add_smul, R.exp_add_of_commute h, characterLog_mul] }
  have hμ : Continuous μ :=
    (continuous_characterLog χ hχ).comp (R.continuous_exp.comp (continuous_id.smul continuous_const))
  simpa [μ, smul_eq_mul] using map_real_smul μ hμ t (1 : ℝ)

private theorem characterLog_exp_add (χ : G →* ℝˣ) (hχ : Continuous χ) (X Y : R.lieAlgebra) :
    characterLog χ (R.exp (X + Y)) = characterLog χ (R.exp X) + characterLog χ (R.exp Y) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let g (n : ℕ) : G := (R.exp ((n : ℝ)⁻¹ • X) * R.exp ((n : ℝ)⁻¹ • Y)) ^ n
  have hemb := Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding
  have h := tendsto_exp_mul_exp_pow (X : 𝔸) (Y : 𝔸)
  have hg : Tendsto g atTop (𝓝 (R.exp (X + Y))) := by
    apply hemb.tendsto_nhds_iff.mpr
    change Tendsto (fun n => (R.toUnits (g n) : 𝔸)) atTop (𝓝 (R.toUnits (R.exp (X + Y)) : 𝔸))
    simp only [g, map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul, coe_toUnits_exp]
    exact h
  have hc := (continuous_characterLog χ hχ).continuousAt.tendsto.comp hg
  have hEq : (fun n => characterLog χ (g n)) =ᶠ[atTop]
      fun _ => characterLog χ (R.exp X) + characterLog χ (R.exp Y) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hmul := mul_inv_cancel₀ hn'
    simp only [g, characterLog_pow, characterLog_mul, R.characterLog_exp_smul χ hχ,
      mul_add, ← mul_assoc, hmul, one_mul]
  exact tendsto_nhds_unique hc (tendsto_const_nhds.congr' hEq.symm)

private def characterLogLinear (χ : G →* ℝˣ) (hχ : Continuous χ) : R.lieAlgebra →ₗ[ℝ] ℝ where
  toFun X := characterLog χ (R.exp X)
  map_add' := R.characterLog_exp_add χ hχ
  map_smul' t X := R.characterLog_exp_smul χ hχ X t

private theorem exp_adjoint (g : G) (X : R.lieAlgebra) :
    R.exp (R.adjoint g X) = g * R.exp X * g⁻¹ := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  apply R.toUnits_injective
  apply Units.ext
  simp only [coe_toUnits_exp, coe_adjoint_apply, map_mul, map_inv, Units.val_mul]
  exact NormedSpace.exp_units_conj (R.toUnits g) (X : 𝔸)

/-- The logarithm of any continuous real character on exponentials is represented by
an element of the Lie split component under the positive trace form. -/
theorem exists_characterLog_trace (χ : G →* ℝˣ) (hχ : Continuous χ) :
    ∃ Z : R.lieSplitComponent, ∀ X : R.lieAlgebra,
      characterLog χ (R.exp X) = involutionTraceForm R.dagger ((Z : R.lieAlgebra) : 𝔸) X := by
  let ℓ := R.characterLogLinear χ hχ
  let B := (involutionTraceForm R.dagger).restrict R.lieAlgebra.toSubmodule
  have hB : Function.Injective B := by
    apply (injective_iff_map_eq_zero B).mpr
    intro X hX
    by_contra hn
    have hx : (X : 𝔸) ≠ 0 := fun h => hn (Subtype.ext h)
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive hx
    have h := LinearMap.congr_fun hX X
    change involutionTraceForm R.dagger (X : 𝔸) X = 0 at h
    linarith
  have hsurj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := R.lieAlgebra)).symm).mp hB
  obtain ⟨Z, hZ⟩ := hsurj ℓ
  have hadj (g : G) (X : R.lieAlgebra) : ℓ (R.adjoint g X) = ℓ X := by
    change characterLog χ (R.exp (R.adjoint g X)) = characterLog χ (R.exp X)
    rw [R.exp_adjoint, characterLog_mul, characterLog_mul, characterLog_inv]
    ring
  have hfix (g : G) : R.adjoint g Z = Z := by
    obtain ⟨g', hg'⟩ := R.dagger_mem_range g
    apply hB
    ext X
    calc
      B (R.adjoint g Z) X = B Z (R.adjoint g' X) := by
        change involutionTraceForm R.dagger ((R.adjoint g Z : R.lieAlgebra) : 𝔸) X =
          involutionTraceForm R.dagger (Z : 𝔸) ((R.adjoint g' X : R.lieAlgebra) : 𝔸)
        rw [coe_adjoint_apply, coe_adjoint_apply, hg', involutionTraceForm_mul_right,
          involutionTraceForm_mul_left, ← AlgebraInvolution.units_inv]
        simp only [AlgebraInvolution.units_val, mul_assoc]
      _ = B Z X := by simp only [hZ, hadj]
  have hcomm (X : R.lieAlgebra) : Commute (Z : 𝔸) (X : 𝔸) := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have := moduleNormedRing_completeSpace 𝔸
    have hc (t : ℝ) :
        NormedSpace.exp (t • (X : 𝔸)) * (Z : 𝔸) = (Z : 𝔸) * NormedSpace.exp (t • (X : 𝔸)) := by
      let g := R.exp (t • X)
      let u := R.toUnits g
      have h := congrArg (fun W : R.lieAlgebra => (W : 𝔸)) (hfix g)
      rw [coe_adjoint_apply] at h
      have he : (u : 𝔸) * (Z : 𝔸) = (Z : 𝔸) * (u : 𝔸) := by
        calc
          (u : 𝔸) * (Z : 𝔸) = ((u : 𝔸) * (Z : 𝔸) * (u⁻¹ : 𝔸ˣ)) * (u : 𝔸) := by
            rw [mul_assoc _ ((u⁻¹ : 𝔸ˣ) : 𝔸), ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
          _ = _ := congrArg (fun a : 𝔸 => a * (u : 𝔸)) h
      have hv : (u : 𝔸) = NormedSpace.exp (t • (X : 𝔸)) := R.coe_toUnits_exp (t • X)
      rwa [← hv]
    have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (X : 𝔸))) (X : 𝔸) 0 := by
      simpa using hasDerivAt_exp_smul_const (X : 𝔸) (0 : ℝ)
    have ha := hd.mul_const (Z : 𝔸)
    have hb := hd.const_mul (Z : 𝔸)
    rw [show (fun t : ℝ => NormedSpace.exp (t • (X : 𝔸)) * (Z : 𝔸)) =
      (fun t : ℝ => (Z : 𝔸) * NormedSpace.exp (t • (X : 𝔸))) from funext hc] at ha
    exact (ha.unique hb).symm
  have hk {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra) : ℓ X = 0 := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have := moduleNormedRing_completeSpace 𝔸
    have he : R.exp X ∈ R.maximalCompact := by
      apply (R.mem_maximalCompact_iff_dagger_mul_self _).mpr
      rw [coe_toUnits_exp, involution_apply_exp, R.mem_realKAlgebra.mp hX,
        ← exp_add_of_commute' ((Commute.refl (X : 𝔸)).neg_left),
        neg_add_cancel, NormedSpace.exp_zero]
    exact characterLog_eq_zero_on_compact χ hχ R.isCompact_maximalCompact he
  have hskew : Z - R.daggerLie Z ∈ R.realKAlgebra := by
    apply R.mem_realKAlgebra.mpr
    change R.dagger ((Z : 𝔸) - R.dagger (Z : 𝔸)) = -((Z : 𝔸) - R.dagger (Z : 𝔸))
    rw [map_sub, R.dagger.apply_apply, neg_sub]
  have hZfixed : R.dagger (Z : 𝔸) = Z := by
    let V := Z - R.daggerLie Z
    have hv : R.dagger (V : 𝔸) = -(V : 𝔸) := R.mem_realKAlgebra.mp hskew
    have hzero : (V : 𝔸) = 0 := by
      by_contra hn
      have hp := involutionTraceForm_self_pos R.dagger_isPositive hn
      have hBV : involutionTraceForm R.dagger (Z : 𝔸) (V : 𝔸) = 0 :=
        (LinearMap.congr_fun hZ V).trans (hk hskew)
      have hd : involutionTraceForm R.dagger (R.dagger (Z : 𝔸)) (V : 𝔸) =
          involutionTraceForm R.dagger (Z : 𝔸) (R.dagger (V : 𝔸)) := by
        simp only [involutionTraceForm_apply, R.dagger.apply_apply]
        rw [regularTrace_mul_comm (Z : 𝔸) (V : 𝔸),
          regularTrace_mul_comm (R.dagger (V : 𝔸)) (R.dagger (Z : 𝔸)), add_comm]
      change involutionTraceForm R.dagger ((Z : 𝔸) - R.dagger (Z : 𝔸)) (V : 𝔸) > 0 at hp
      rw [LinearMap.BilinForm.sub_left, hd, hv, LinearMap.BilinForm.neg_right, hBV] at hp
      linarith
    exact (sub_eq_zero.mp hzero).symm
  exact ⟨⟨Z, R.mem_lieSplitComponent_iff_commute.mpr ⟨hZfixed, hcomm⟩⟩,
    fun X => (LinearMap.congr_fun hZ X).symm⟩

section SplitWeightCharacters

variable {d : ℕ} (b : Module.Basis (Fin d) ℝ R.lieSplitComponent)
  (hcomm : ∀ (g : G) (i : Fin d), Commute (R.toUnits g : 𝔸) (R.splitBasisFamily b i))

/-- The weight character of a split basis element, as a group homomorphism to real units. -/
def splitWeightCharacter (i : Fin d) : G →* ℝˣ where
  toFun g := Units.mk0 _ (weightCharacter_ne_zero (hcomm g i))
  map_one' := Units.ext (by
    change weightCharacter (R.splitBasisFamily b i) (R.toUnits 1 : 𝔸) = 1
    simp)
  map_mul' g h := Units.ext (by
    change weightCharacter (R.splitBasisFamily b i) (R.toUnits (g * h) : 𝔸) =
      weightCharacter (R.splitBasisFamily b i) (R.toUnits g : 𝔸) *
        weightCharacter (R.splitBasisFamily b i) (R.toUnits h : 𝔸)
    rw [map_mul, Units.val_mul, weightCharacter_mul (hcomm g i) (hcomm h i)])

theorem continuous_splitWeightCharacter (i : Fin d) :
    Continuous (R.splitWeightCharacter b hcomm i) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  exact continuous_weightCharacter_units R.isEmbedding.continuous (fun g => hcomm g i)

theorem characterLog_splitWeightCharacter_exp (hb : R.IsIntegralWeightBasis b)
    (i : Fin d) (X : R.pSpace) :
    characterLog (R.splitWeightCharacter b hcomm i) (R.exp X) =
      regularTrace 𝔸 (R.splitBasisFamily b i * (X.val : 𝔸)) := by
  let := moduleNormedRing 𝔸
  change Real.log (weightCharacter (R.splitBasisFamily b i) (R.toUnits (R.exp X) : 𝔸)) = _
  have h := (R.commute_of_mem_lieSplitComponent (b i).property X.val).symm
  rw [coe_toUnits_exp, weightCharacter_exp R.dagger R.dagger_isPositive (hb i)
    (R.mem_pSpace.mp X.property) h, Real.log_exp]

theorem toUnits_mem_zeroHull_iff_characterLog (g : G) :
    R.toUnits g ∈ R.zeroHull b ↔ ∀ i, characterLog (R.splitWeightCharacter b hcomm i) g = 0 := by
  have hsq (x : ℝ) : x ^ 2 = 1 ↔ |x| = 1 := by
    refine ⟨fun h => ?_, fun h => by rw [← sq_abs, h, one_pow]⟩
    simpa only [abs_one] using (sq_eq_sq_iff_abs_eq_abs x 1).mp (h.trans (one_pow 2).symm)
  simp only [characterLog_eq_zero_iff]
  change (R.toUnits g ∈ R.hull ∧ ∀ i, Commute (R.toUnits g : 𝔸) (R.splitBasisFamily b i) ∧
    weightCharacter (R.splitBasisFamily b i) (R.toUnits g : 𝔸) ^ 2 = 1) ↔
      ∀ i, |weightCharacter (R.splitBasisFamily b i) (R.toUnits g : 𝔸)| = 1
  exact ⟨fun h i => (hsq _).mp (h.2 i).2,
    fun h => ⟨R.toUnits_mem_hull g, fun i => ⟨hcomm g i, (hsq _).mpr (h i)⟩⟩⟩

include hcomm in
/-- The zero group is the inverse image of the character-square hull when the group
commutes with the split basis. -/
theorem mem_zeroGroup_iff_toUnits_mem_zeroHull (hb : R.IsIntegralWeightBasis b) (g : G) :
    g ∈ R.zeroGroup ↔ R.toUnits g ∈ R.zeroHull b := by
  rw [R.toUnits_mem_zeroHull_iff_characterLog b hcomm]
  constructor
  · intro hg i
    exact (characterLog_eq_zero_iff _ _).mpr
      (R.mem_zeroGroup_iff_abs.mp hg _ (R.continuous_splitWeightCharacter b hcomm i))
  · intro hg
    apply R.mem_zeroGroup_iff_abs.mpr
    intro χ hχ
    obtain ⟨Z, hZ⟩ := R.exists_characterLog_trace χ hχ
    obtain ⟨e, he⟩ := (cartanDecomposition 𝔸 G R).1
    obtain ⟨⟨k, X⟩, hg'⟩ := e.surjective g
    rw [show e (k, X) = (k : G) * R.exp X from congrFun he (k, X)] at hg'
    have htrace (i : Fin d) : regularTrace 𝔸 (R.splitBasisFamily b i * (X.val : 𝔸)) = 0 := by
      rw [← R.characterLog_splitWeightCharacter_exp b hcomm hb]
      have h := hg i
      rw [← hg', characterLog_mul, characterLog_eq_zero_on_compact _
        (R.continuous_splitWeightCharacter b hcomm i) R.isCompact_maximalCompact k.property,
        zero_add] at h
      exact h
    let E : R.lieSplitComponent →ₗ[ℝ] 𝔸 :=
      R.lieAlgebra.toSubmodule.subtype.comp R.lieSplitComponent.subtype
    let L := ((involutionTraceForm R.dagger).flip (X.val : 𝔸)).comp E
    have hL : L = 0 := by
      apply b.ext
      intro i
      have hi := (R.mem_lieSplitComponent_iff_commute.mp (b i).property).1
      change involutionTraceForm R.dagger (R.splitBasisFamily b i) (X.val : 𝔸) = 0
      change R.dagger (R.splitBasisFamily b i) = R.splitBasisFamily b i at hi
      rw [involutionTraceForm_apply, hi, R.mem_pSpace.mp X.property,
        regularTrace_mul_comm (X.val : 𝔸) (R.splitBasisFamily b i), htrace, add_zero]
    apply (characterLog_eq_zero_iff χ g).mp
    rw [← hg', characterLog_mul, characterLog_eq_zero_on_compact χ hχ R.isCompact_maximalCompact
      k.property, zero_add, hZ]
    exact LinearMap.congr_fun hL Z

end SplitWeightCharacters

end RealReductiveGroup

end Langlands.RealReductive
