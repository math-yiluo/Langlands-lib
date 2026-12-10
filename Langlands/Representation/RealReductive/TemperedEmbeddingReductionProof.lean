import Langlands.Representation.RealReductive.TemperedEmbeddingReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof
import Langlands.Representation.RealReductive.InductionStatementProof
import Langlands.Representation.RealReductive.InnerTypeProof

/-! # The split-character reduction for tempered embedding -/

noncomputable section

open Filter Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Multiply a Hilbert action by the inverse of a continuous real character. -/
private abbrev inverseRealTwist (π : HilbertRepresentation.{v, w} G)
    (c : G →* ℝˣ) (hc : Continuous c) : HilbertRepresentation.{v, w} G where
  Space := π.Space
  action :=
    { toFun := fun g => ((c g : ℝ) : ℂ)⁻¹ • π.action g
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul, Complex.ofReal_mul, mul_inv, smul_mul_smul_comm] }
  continuous_action := by
    have h : Continuous fun g => ((c g : ℝ) : ℂ)⁻¹ :=
      (Complex.continuous_ofReal.comp (Units.continuous_val.comp hc)).inv₀
        fun g => Complex.ofReal_ne_zero.mpr (c g).ne_zero
    exact ((h.comp continuous_fst).smul π.continuous_action).congr fun _ => rfl

omit [IsTopologicalGroup G] in
private theorem inverseRealTwist_action (π : HilbertRepresentation.{v, w} G)
    (c : G →* ℝˣ) (hc : Continuous c) (g : G) (x : π.Space) :
    (inverseRealTwist π c hc).action g x = ((c g : ℝ) : ℂ)⁻¹ • π.action g x :=
  rfl

omit [IsTopologicalGroup G] in
private theorem inverseRealTwist_irreducible {π : HilbertRepresentation.{v, w} G}
    (hπ : π.IsIrreducible) (c : G →* ℝˣ) (hc : Continuous c) :
    (inverseRealTwist π c hc).IsIrreducible := by
  refine ⟨hπ.1, fun W hW h => hπ.2 W hW ?_⟩
  intro g x hx
  have hm := W.smul_mem ((c g : ℝ) : ℂ) (h g x hx)
  rwa [inverseRealTwist_action, smul_smul, mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (c g).ne_zero), one_smul] at hm

private theorem inverseRealTwist_tempered {π : HilbertRepresentation.{v, w} G}
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}
    (hπ : IsTempered R π μ) (c : G →* ℝˣ) (hc : Continuous c)
    (h₀ : ∀ m : R.zeroGroup, c m = 1) : IsTempered R (inverseRealTwist π c hc) μ := by
  have hzero (m : R.zeroGroup) (x : π.Space) :
      (inverseRealTwist π c hc).action (m : G) x = π.action (m : G) x := by
    rw [inverseRealTwist_action, h₀, Units.val_one, Complex.ofReal_one, inv_one, one_smul]
  have hk (x : π.Space) :
      x ∈ kFiniteVectors (linearRepresentation (inverseRealTwist π c hc).action) R.maximalCompact ↔
      x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact := by
    rw [mem_kFiniteVectors_iff, mem_kFiniteVectors_iff]
    have h : (fun k : R.maximalCompact => (inverseRealTwist π c hc).action (k : G) x) =
        fun k : R.maximalCompact => π.action (k : G) x := funext fun k =>
      hzero ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ x
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range
        fun k : R.maximalCompact => (inverseRealTwist π c hc).action (k : G) x)) ↔
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact => π.action (k : G) x))
    rw [h]
  refine ⟨fun m x y => ?_, fun p hp v hv w hw => ?_⟩
  · rw [hzero, hzero]
    exact hπ.1 m x y
  · have heq : (fun m : R.zeroGroup => ⟪v, (inverseRealTwist π c hc).action (m : G) w⟫_ℂ) =
        fun m : R.zeroGroup => ⟪v, π.action (m : G) w⟫_ℂ :=
      funext fun m => congrArg (inner ℂ v) (hzero m w)
    rw [heq]
    exact hπ.2 p hp v ((hk v).mp hv) w ((hk w).mp hw)

/-- The modulus of the split character of a representation, extended trivially on `⁰G`. -/
private def splitCharacterModulus (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (ω : R.splitComponent →* ℂˣ) : G →* ℝˣ where
  toFun g := Units.mk0 ‖(ω (R.splitProjection hR g) : ℂ)‖
    (norm_ne_zero_iff.mpr (ω (R.splitProjection hR g)).ne_zero)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

private theorem splitCharacterModulus_pos (hR : R.IsInnerType) (ω : R.splitComponent →* ℂˣ)
    (g : G) : 0 < (splitCharacterModulus R hR ω g : ℝ) :=
  norm_pos_iff.mpr (ω (R.splitProjection hR g)).ne_zero

private theorem splitCharacterModulus_zeroGroup (hR : R.IsInnerType) (ω : R.splitComponent →* ℂˣ)
    (m : R.zeroGroup) : splitCharacterModulus R hR ω m = 1 := by
  apply Units.ext
  change ‖(ω (R.splitProjection hR (m : G)) : ℂ)‖ = 1
  rw [R.splitProjection_zeroGroup, map_one, Units.val_one, norm_one]

private theorem continuous_splitCharacterModulus (hR : R.IsInnerType) (ω : R.splitComponent →* ℂˣ)
    (hω : Continuous fun a => (ω a : ℂ)) : Continuous (splitCharacterModulus R hR ω) := by
  have h : Continuous fun g => (splitCharacterModulus R hR ω g : ℝ) :=
    (hω.comp (R.continuous_splitProjection hR)).norm
  exact Units.continuous_iff.mpr ⟨h, h.inv₀ fun g => (splitCharacterModulus R hR ω g).ne_zero⟩

private theorem hasSplitCharacter_as_inverse {π : HilbertRepresentation.{v, w} G}
    {ω : R.splitComponent →* ℂˣ} (hω : HasSplitCharacter R π ω)
    (a : R.splitComponent) (x : π.Space) : π.action (a : G) x = ((ω⁻¹) a : ℂ)⁻¹ • x := by
  simpa only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv] using hω a x

private theorem inverseModulusTwist_unitary {π : HilbertRepresentation.{v, w} G}
    (hR : R.IsInnerType) {ω : R.splitComponent →* ℂˣ} (hω : HasSplitCharacter R π ω)
    (hc : Continuous (splitCharacterModulus R hR ω)) (hπ : IsUnitaryOnZeroGroup R π) :
    (inverseRealTwist π (splitCharacterModulus R hR ω) hc).IsUnitary := by
  intro g x y
  let a := R.splitProjection hR g
  let m := R.zeroProjection hR g
  let z : ℂ := (‖(ω a : ℂ)‖ : ℂ)⁻¹ * (ω a : ℂ)
  have ha (v : π.Space) :
      (inverseRealTwist π (splitCharacterModulus R hR ω) hc).action g v =
        z • π.action (m : G) v := by
    rw [inverseRealTwist_action,
      R.action_eq_smul_action_zeroProjection hR ω⁻¹ π (hasSplitCharacter_as_inverse hω),
      smul_smul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
    rfl
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (ω a).ne_zero)]
  rw [ha x, ha y, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', hz, hπ m x y]
  simp

private theorem mem_parabolicSplitPart (P : ParabolicPair R) (H : R.lieSplitComponent) :
    ((H : R.lieAlgebra) : 𝔸) ∈ P.splitPart := by
  have h := R.mem_lieSplitComponent_iff_commute.mp H.property
  exact P.mem_splitPart _ (H : R.lieAlgebra).property h.1 fun Y hY _ => (h.2 ⟨Y, hY⟩).eq

private theorem positiveCharacter_zeroLevi (P : ParabolicPair R) (c : G →* ℝˣ)
    (hc : Continuous c) (hpos : ∀ g, 0 < (c g : ℝ)) (m : P.zeroLeviSubgroup) :
    c (m : G) = 1 := by
  have hs := m.property.2 (c.comp P.leviSubgroup.subtype) (hc.comp continuous_subtype_val)
  have hs' : (c (m : G) : ℝ) ^ 2 = 1 := congrArg Units.val hs
  apply Units.ext
  change (c (m : G) : ℝ) = 1
  exact (abs_of_pos (hpos m)).symm.trans
    (by simpa only [abs_one] using
      (sq_eq_sq_iff_abs_eq_abs (c (m : G) : ℝ) 1).mp (hs'.trans (one_pow 2).symm))

private theorem continuousCharacter_nilradical (P : ParabolicPair R) (c : G →* ℝˣ)
    (hc : Continuous c) {n : G} (hn : n ∈ P.nilradicalSubgroup) : c n = 1 := by
  let := moduleNormedRing 𝔸
  let a := R.exp P.regularLie
  have ha : R.toUnits a = P.regularUnit := R.toUnits_exp _
  have hl : Tendsto (fun m : ℕ => MulAut.conj (a ^ m)⁻¹ n) atTop (𝓝 1) := by
    apply R.isEmbedding.tendsto_nhds_iff.mpr
    rw [map_one]
    have h :=
      (mem_contractionSubgroup.mp (P.toUnits_mem_contractUnits_of_mem_nilradicalSubgroup hn)).2
    convert h using 1
    funext m
    simp only [Function.comp_apply, MulAut.conj_apply]
    simp only [map_mul, map_inv, map_pow, ha]
  have heq : (fun m : ℕ => c (MulAut.conj (a ^ m)⁻¹ n)) = fun _ => c n := by
    funext m
    rw [MulAut.conj_apply, inv_inv]
    simp only [map_mul, map_inv, map_pow]
    rw [mul_comm _ (c n), mul_assoc, inv_mul_cancel, mul_one]
  have h := hc.continuousAt.tendsto.comp hl
  rw [Function.comp_def, heq, map_one] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds).symm

section SmoothScalar

variable {H : Type*} [Group H] [TopologicalSpace H] {ι : Type*}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {γ : ι → Multiplicative ℝ →* H}

/-- The coefficients and derivative words in the Leibniz rule for a scalar
whose right derivative along `γ i` is multiplication by `d i`. -/
private def scalarDerivativeTerms (d : ι → ℝ) : List ι → List (ℝ × List ι)
  | [] => [(1, [])]
  | i :: w => (scalarDerivativeTerms d w).flatMap fun q => [(q.1, i :: q.2), (q.1 * d i, q.2)]

private theorem smoothAlong_scalarEigenfunction_smul {f : H → E} {s : H → ℝ}
    (hf : IsSmoothAlong γ f) (hs : Continuous s) (d : ι → ℝ)
    (hd : ∀ i h, HasDerivAt (fun t : ℝ => s (h * γ i (Multiplicative.ofAdd t))) (d i * s h) 0) :
    IsSmoothAlong γ (fun h => s h • f h) := by
  obtain ⟨D, hD0, hDc, hDd⟩ := hf
  let sumTerms (L : List (ℝ × List ι)) (h : H) := (L.map fun q => (q.1 * s h) • D q.2 h).sum
  have hcont (L : List (ℝ × List ι)) : Continuous (sumTerms L) := by
    induction L with
    | nil => exact continuous_const
    | cons q L ih =>
      exact ((continuous_const.mul hs).smul (hDc q.2)).add ih
  have hderiv (i : ι) (h : H) (L : List (ℝ × List ι)) :
      HasDerivAt (fun t : ℝ => sumTerms L (h * γ i (Multiplicative.ofAdd t)))
        (sumTerms (L.flatMap fun q => [(q.1, i :: q.2), (q.1 * d i, q.2)]) h) 0 := by
    induction L with
    | nil => exact hasDerivAt_const _ _
    | cons q L ih =>
      have hq := ((hd i h).const_mul q.1).smul (hDd i q.2 h)
      convert hq.add ih using 1
      · rfl
      · simp only [sumTerms, List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
          List.sum_cons, mul_assoc, add_assoc, map_one, mul_one,
          show Multiplicative.ofAdd (0 : ℝ) = 1 from rfl]
  refine ⟨fun w => sumTerms (scalarDerivativeTerms d w), ?_, fun w => hcont _, fun i w h => ?_⟩
  · funext h
    simp [sumTerms, scalarDerivativeTerms, hD0]
  · exact hderiv i h (scalarDerivativeTerms d w)

end SmoothScalar

private theorem inverseCharacter_smul_smoothAlong
    (c : G →* ℝˣ) (hc : Continuous c) (ℓ : 𝔸 →ₗ[ℝ] ℝ)
    (hexp : ∀ X : R.lieAlgebra, (c (R.exp X) : ℝ) = Real.exp (ℓ (X : 𝔸)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : G → E}
    (hF : IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F) :
    IsSmoothAlong (R.coverOneParameter (MonoidHom.id G))
      (fun g => ((c g : ℝ) : ℂ)⁻¹ • F g) := by
  let s : G → ℝ := fun g => (c g : ℝ)⁻¹
  have hs : Continuous s :=
    (Units.continuous_val.comp hc).inv₀ fun g => (c g).ne_zero
  have hd (X : R.lieAlgebra) (g : G) :
      HasDerivAt (fun t : ℝ => s (g * R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t)))
        (-ℓ (X : 𝔸) * s g) 0 := by
    have htraj : (fun t : ℝ => s (g * R.coverOneParameter (MonoidHom.id G) X (Multiplicative.ofAdd t))) =
        fun t => s g * Real.exp (t * (-ℓ (X : 𝔸))) := by
      funext t
      rw [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply]
      simp only [s, map_mul, Units.val_mul, hexp,
        show ((t • X : R.lieAlgebra) : 𝔸) = t • (X : 𝔸) from rfl,
        map_smul, smul_eq_mul, mul_inv, ← Real.exp_neg, mul_neg]
    rw [htraj]
    simpa only [id_eq, zero_mul, one_mul, Real.exp_zero, mul_one, mul_comm (s g)] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (-ℓ (X : 𝔸))).exp.const_mul (s g))
  have heq : (fun g => ((c g : ℝ) : ℂ)⁻¹ • F g) = fun g => s g • F g := by
    funext g
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change ((c g : ℝ) : ℂ)⁻¹ • F g = ((s g : ℝ) : ℂ) • F g
    rw [Complex.ofReal_inv]
  rw [heq]
  exact smoothAlong_scalarEigenfunction_smul hF hs (fun X => -ℓ (X : 𝔸)) hd

private theorem shiftNormalizedInductionSmooth (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (η : P.ComplexDual)
    (c : G →* ℝˣ) (hc : Continuous c) (hpos : ∀ g, 0 < (c g : ℝ))
    (ℓ : 𝔸 →ₗ[ℝ] ℝ) (hexp : ∀ X : R.lieAlgebra, (c (R.exp X) : ℝ) = Real.exp (ℓ (X : 𝔸)))
    {F : G → σ.Space} (hF : F ∈ P.normalizedInductionSmooth σ η) :
    (fun g => ((c g : ℝ) : ℂ)⁻¹ • F g) ∈
      P.normalizedInductionSmooth σ (η + ParabolicPair.ComplexDual.ofReal P (ℓ.comp P.splitPart.subtype)) := by
  let α := ParabolicPair.ComplexDual.ofReal P (ℓ.comp P.splitPart.subtype)
  refine ⟨inverseCharacter_smul_smoothAlong c hc ℓ hexp hF.1, fun g m X n => ?_⟩
  have hm := positiveCharacter_zeroLevi P c hc hpos (P.coverMIdHom m)
  have hn := continuousCharacter_nilradical P c hc (P.coverN_id.le n.property)
  have hA : ((c (P.coverA (MonoidHom.id G) X) : ℝ) : ℂ) = Complex.exp (α X) := by
    rw [P.coverA_id, hexp, Complex.ofReal_exp]
    rfl
  change c (m : G) = 1 at hm
  have hcman : ((c (g * m * P.coverA (MonoidHom.id G) X * n) : ℝ) : ℂ)⁻¹ =
      Complex.exp (-α X) * ((c g : ℝ) : ℂ)⁻¹ := by
    rw [map_mul, map_mul, map_mul, hm, hn, mul_one, mul_one, Units.val_mul,
      Complex.ofReal_mul, hA, mul_inv, ← Complex.exp_neg, mul_comm]
  simp only [hcman, hF.2 g m X n, map_smul, smul_smul]
  rw [mul_right_comm (Complex.exp (-α X)), ← Complex.exp_add]
  have hphase : -α X + -(η X + (P.rho X : ℂ)) = -(η X + α X + (P.rho X : ℂ)) := by ring
  rw [hphase]
  rfl

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

/-- In the compact picture, a positive character trivial on `K` multiplies each
normalized induction operator by its value and shifts the parameter by its
logarithmic derivative on the split component. -/
private theorem shiftNormalizedInduction (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (η : P.ComplexDual)
    (c : G →* ℝˣ) (hc : Continuous c) (hpos : ∀ g, 0 < (c g : ℝ))
    (hcK : ∀ k : R.maximalCompact, c (k : G) = 1)
    (ℓ : 𝔸 →ₗ[ℝ] ℝ) (hexp : ∀ X : R.lieAlgebra, (c (R.exp X) : ℝ) = Real.exp (ℓ (X : 𝔸))) :
    let ν := η + ParabolicPair.ComplexDual.ofReal P (ℓ.comp P.splitPart.subtype)
    ∃ e : (P.normalizedInduction σ η).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
      ∀ g x, (P.normalizedInduction σ ν).action g (e x) =
        ((c g : ℝ) : ℂ) • e ((P.normalizedInduction σ η).action g x) := by
  let ν := η + ParabolicPair.ComplexDual.ofReal P (ℓ.comp P.splitPart.subtype)
  let e : (P.normalizedInduction σ η).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space :=
    LinearIsometryEquiv.ofEq _ _ ((P.normalizedInductionSpace_eq_compact σ η).trans
      (P.normalizedInductionSpace_eq_compact σ ν).symm)
  let shift (F : P.normalizedInductionSmooth σ η) : P.normalizedInductionSmooth σ ν :=
    ⟨fun g => ((c g : ℝ) : ℂ)⁻¹ • F.1 g, shiftNormalizedInductionSmooth P σ η c hc hpos ℓ hexp F.2⟩
  have he (F : P.normalizedInductionSmooth σ η) :
      e (P.normalizedInductionEmbed σ η F) = P.normalizedInductionEmbed σ ν (shift F) := by
    apply Subtype.ext
    change P.normalizedInductionRestrict σ η F = P.normalizedInductionRestrict σ ν (shift F)
    apply congrArg (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ)
    ext k
    change F.1 k = ((c (k : G) : ℝ) : ℂ)⁻¹ • F.1 k
    rw [hcK, Units.val_one, Complex.ofReal_one, inv_one, one_smul]
  refine ⟨e, fun g x => ?_⟩
  have hleft := ((P.normalizedInduction σ ν).action g).continuous.comp e.continuous
  have hcst : Continuous (fun _ : (P.normalizedInduction σ η).Space => ((c g : ℝ) : ℂ)) :=
    continuous_const
  have hright : Continuous (fun x => ((c g : ℝ) : ℂ) • e ((P.normalizedInduction σ η).action g x)) :=
    hcst.smul (e.continuous.comp ((P.normalizedInduction σ η).action g).continuous)
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ η).equalizer hleft hright ?_) x
  funext F
  change (P.normalizedInduction σ ν).action g (e (P.normalizedInductionEmbed σ η F)) =
    ((c g : ℝ) : ℂ) • e ((P.normalizedInduction σ η).action g (P.normalizedInductionEmbed σ η F))
  rw [he, P.normalizedInduction_action_embed, P.normalizedInduction_action_embed]
  apply Subtype.ext
  change P.normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν g (shift F)) =
    ((c g : ℝ) : ℂ) • P.normalizedInductionRestrict σ η (P.normalizedInductionTranslation σ η g F)
  simp only [ParabolicPair.normalizedInductionRestrict, LinearMap.comp_apply, ← map_smul]
  apply congrArg (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ)
  ext k
  change ((c (g⁻¹ * (k : G)) : ℝ) : ℂ)⁻¹ • F.1 (g⁻¹ * k) = ((c g : ℝ) : ℂ) • F.1 (g⁻¹ * k)
  rw [map_mul, hcK, mul_one, map_inv, Units.val_inv_eq_inv_val, Complex.ofReal_inv, inv_inv]

/-- The unitary presentation follows by applying the fine constituent assertion
to the discrete-series embedding. -/
private theorem unitaryTemperedEmbedding_of_discreteSeriesInduction
    (hemb : TemperedDiscreteSeriesEmbeddingStatement.{u, v, w})
    (hfine : DiscreteSeriesInductionFineConstituentsStatement.{u, v, w}) :
    UnitaryTemperedEmbeddingStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ _ μ _ π hconn hirr ht hu
  obtain ⟨P, σ, η, hP, hσ, hσu, hη, he⟩ := hemb 𝔸 G R μ π hconn hirr hu ht
  exact hfine 𝔸 G R P σ η π hconn hP hσ hσu hη hirr hu he

/-- A unitary presentation gives the split-character presentation by twisting
and shifting the induction parameter. -/
private theorem temperedEmbedding_of_unitaryTemperedEmbedding
    (hu : UnitaryTemperedEmbeddingStatement.{u, v, w}) : TemperedEmbeddingStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R _ _ μ _ π hconn hirr ht
  refine ⟨hu 𝔸 G R μ π hconn hirr ht, ?_⟩
  intro ω hω
  let hR := connectedRealPointsInnerType 𝔸 G R hconn
  let _ : Nontrivial π.Space := hirr.1
  have hinv := continuous_splitCharacter_of_action π ω⁻¹ (hasSplitCharacter_as_inverse hω)
  have hωc : Continuous fun a => (ω a : ℂ) := by
    refine (hinv.inv₀ fun a => (ω⁻¹ a).ne_zero).congr fun a => ?_
    change (↑(ω⁻¹ a) : ℂ)⁻¹ = (ω a : ℂ)
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_inv]
  let c := splitCharacterModulus R hR ω
  have hc : Continuous c := continuous_splitCharacterModulus hR ω hωc
  have hpos : ∀ g, 0 < (c g : ℝ) := splitCharacterModulus_pos hR ω
  have h₀ : ∀ m : R.zeroGroup, c (m : G) = 1 := splitCharacterModulus_zeroGroup hR ω
  obtain ⟨P, δ, η, hP, hδ, hη, e, he⟩ := hu 𝔸 G R μ (inverseRealTwist π c hc) hconn
    (inverseRealTwist_irreducible hirr c hc) (inverseRealTwist_tempered ht c hc h₀)
    (inverseModulusTwist_unitary hR hω hc ht.1)
  obtain ⟨Z, hZ⟩ := R.exists_characterLog_trace c hc
  let ℓ := involutionTraceForm R.dagger ((Z : R.lieAlgebra) : 𝔸)
  have hexp (X : R.lieAlgebra) : (c (R.exp X) : ℝ) = Real.exp (ℓ (X : 𝔸)) := by
    change (c (R.exp X) : ℝ) = Real.exp (involutionTraceForm R.dagger ((Z : R.lieAlgebra) : 𝔸) X)
    rw [← hZ X]
    exact (Real.exp_log (hpos _)).symm
  let ν := η + ParabolicPair.ComplexDual.ofReal P (ℓ.comp P.splitPart.subtype)
  have hRe (a : P.splitPart) : (ν a).re = ℓ (a : 𝔸) := by
    change (η a + (ℓ (a : 𝔸) : ℂ)).re = ℓ (a : 𝔸)
    rw [Complex.add_re, hη, Complex.ofReal_re, zero_add]
  obtain ⟨e', he'⟩ := shiftNormalizedInduction P δ η c hc hpos
    (fun k => h₀ ⟨k, R.maximalCompact_le_zeroGroup k.property⟩) ℓ hexp
  refine ⟨P, δ, ν, hP, hδ, ?_, ?_, ⟨(e.trans e').toContinuousLinearEquiv, ?_⟩⟩
  · intro H
    refine ⟨⟨_, mem_parabolicSplitPart P H⟩, rfl, ?_⟩
    rw [hRe]
    change involutionTraceForm R.dagger ((Z : R.lieAlgebra) : 𝔸) (H : R.lieAlgebra) = _
    rw [← hZ (H : R.lieAlgebra)]
    let a : R.splitComponent := ⟨R.exp H, R.exp_mem_splitComponent H.property⟩
    change Real.log ‖(ω (R.splitProjection hR (a : G)) : ℂ)‖ = Real.log ‖(ω a : ℂ)‖
    rw [R.splitProjection_splitComponent]
  · intro a ha
    rw [hRe]
    change involutionTraceForm R.dagger ((Z : R.lieAlgebra) : 𝔸) (a : 𝔸) = 0
    rw [involutionTraceForm_apply, (R.mem_lieSplitComponent_iff_commute.mp Z.property).1,
      P.dagger_eq _ a.property]
    change traceForm ((Z : R.lieAlgebra) : 𝔸) (a : 𝔸) +
      traceForm (a : 𝔸) ((Z : R.lieAlgebra) : 𝔸) = 0
    rw [traceForm_comm ((Z : R.lieAlgebra) : 𝔸) (a : 𝔸), ha Z, add_zero]
  · intro g x
    have h := he g x
    rw [inverseRealTwist_action, map_smul] at h
    change e' (e (π.action g x)) = (P.normalizedInduction δ ν).action g (e' (e x))
    rw [he', ← h, map_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (c g).ne_zero),
      one_smul]

/-- The fine constituent assertion and the split-character twist give the two
reductions for the tempered induction presentation. -/
theorem temperedEmbeddingReduction : TemperedEmbeddingReductionStatement.{u, v, w} :=
  ⟨unitaryTemperedEmbedding_of_discreteSeriesInduction, temperedEmbedding_of_unitaryTemperedEmbedding⟩

end Langlands.RealReductive
