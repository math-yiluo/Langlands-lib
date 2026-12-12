import Langlands.Representation.RealReductive.ParabolicRefinementCovariance
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.Archimedean.CoverTranslatedRightWords
import Langlands.Representation.Archimedean.CoverRefinementSubgroups

/-!
# The sections of induction in stages

Let `P = M_P A_P N_P` be a parabolic pair of `G`, `Q = M_Q A_Q N_Q` a parabolic pair of the zero
Levi `M_P`, and `P' = P.refinement Q`, with `M' = M_Q`, `A' = A_Q A_P`, `N' = N_Q N_P`. For a
representation `σ` of `M_Q` and exponents `νQ`, `νP`, the inducing data of `P'` are
`σ' = refinementCoefficient` and `ν' = parabolicRefinementParameter`. This file defines the map
on smooth vectors behind induction in stages (Knapp 1986, §VII.2, (7.5), printed p. 171): a
smooth vector `f` of
`Ind_{P'}(σ' ⊗ e^{ν'})` gives, at each `g ∈ G`, the smooth vector `levelSection g f = (m ↦ f(g m))`
of `Ind_Q(σ ⊗ e^{νQ})`, and `stagesSection f = (g ↦ levelSection g f)` is a smooth vector of
`Ind_P(Ind_Q(σ ⊗ e^{νQ}) ⊗ e^{νP})`.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology Multiplicative Langlands.LinearLieGroup Langlands.Archimedean

namespace Langlands.RealReductive

universe u v w

namespace ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

/-! ### Identity-cover facts -/

/-- The exponential of the zero Levi is the ambient exponential. -/
theorem coe_zeroLevi_exp (X : P.zeroLevi.lieAlgebra) :
    (P.zeroLevi.exp X : G) = R.exp ⟨X, (P.mem_zeroLevi_lieAlgebra.mp X.2).fst⟩ := by
  apply R.toUnits_injective
  rw [← P.zeroLevi_toUnits_apply, P.zeroLevi.toUnits_exp, R.toUnits_exp]

/-- At the identity covering, the one-parameter subgroups of `M_P` are those of `G`. -/
theorem coe_zeroLevi_coverOneParameter_id (X : P.zeroLevi.lieAlgebra) (t : ℝ) :
    ((P.zeroLevi.coverOneParameter (MonoidHom.id P.zeroLeviSubgroup) X (ofAdd t) :
        P.zeroLeviSubgroup) : G) =
      R.coverOneParameter (MonoidHom.id G) (P.zeroLeviLieInclusion X) (ofAdd t) := by
  rw [RealReductiveGroup.coverOneParameter, RealReductiveGroup.coverOneParameter,
    oneParameterLift_id_apply, oneParameterLift_id_apply, P.coe_zeroLevi_exp]
  rfl

/-- The element `exp X`, `X ∈ 𝔞_P`, commutes with `M_P`. -/
theorem commute_coverA_id (x : P.zeroLeviSubgroup) (X : P.splitPart) :
    Commute (x : G) (P.coverA (MonoidHom.id G) X) := by
  rw [coverA_id]
  have h := P.commute_splitPartExp ⟨x, x.2.fst⟩ X
  exact congrArg Subtype.val h

/-- `M_P` normalizes `N_P`. -/
theorem inv_mul_mul_mem_nilradicalSubgroup (x : P.zeroLeviSubgroup) {n : G}
    (hn : n ∈ P.nilradicalSubgroup) :
    (x : G)⁻¹ * n * x ∈ P.nilradicalSubgroup := by
  rw [← P.toUnits_mem_contractUnits_iff] at hn ⊢
  have hx : R.toUnits (x : G) ∈ P.leviUnits := P.toUnits_mem_leviUnits_iff.mpr x.2.fst
  have h := (Subgroup.mem_normalizer_iff''.mp (P.leviUnits_le_normalizer hx)
    (R.toUnits n)).mp hn
  simpa only [map_mul, map_inv] using h

/-! ### The inducing data of the refinement -/

theorem refinementCoefficient_action (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (m : (P.refinement Q).zeroLeviSubgroup) :
    (P.refinementCoefficient Q σ).action m = σ.action ((P.refinementZeroLeviEquiv Q).symm m) :=
  rfl

theorem coe_mem_refinement_zeroLeviSubgroup {m : P.zeroLeviSubgroup}
    (hm : m ∈ Q.zeroLeviSubgroup) : (m : G) ∈ (P.refinement Q).zeroLeviSubgroup :=
  (P.refinementZeroLeviEquiv Q ⟨m, hm⟩).prop

theorem map_nilradicalSubgroup_le_refinement :
    Q.nilradicalSubgroup.map P.zeroLeviSubgroup.subtype ≤ (P.refinement Q).nilradicalSubgroup := by
  intro g hg
  change g ∈ ((P.refinement Q).nilradicalSubgroup : Set G)
  rw [P.refinement_nilradicalSubgroup Q]
  exact Set.mem_mul.mpr ⟨g, hg, 1, P.nilradicalSubgroup.one_mem, mul_one g⟩

theorem nilradicalSubgroup_le_refinement :
    P.nilradicalSubgroup ≤ (P.refinement Q).nilradicalSubgroup := by
  intro g hg
  change g ∈ ((P.refinement Q).nilradicalSubgroup : Set G)
  rw [P.refinement_nilradicalSubgroup Q]
  exact Set.mem_mul.mpr ⟨1, Subgroup.one_mem _, g, hg, one_mul g⟩

/-! ### Comparison of the subgroups at the identity covering -/

/-- `exp X` for `X ∈ 𝔞_Q`, computed in `M_P`, is `exp X` for `X ∈ 𝔞_Q ⊆ 𝔞'`. -/
theorem coe_coverA_id_refinement_left (X : Q.splitPart) :
    ((Q.coverA (MonoidHom.id P.zeroLeviSubgroup) X : P.zeroLeviSubgroup) : G) =
      (P.refinement Q).coverA (MonoidHom.id G) (P.refinementSplitEquiv Q (X, 0)) := by
  rw [Q.coverA_id, P.coe_zeroLevi_exp, (P.refinement Q).coverA_id]
  congr 1
  ext
  simp

/-- `exp Z` for `Z ∈ 𝔞_P` is `exp Z` for `Z ∈ 𝔞_P ⊆ 𝔞'`. -/
theorem coverA_id_refinement_right (Z : P.splitPart) :
    P.coverA (MonoidHom.id G) Z =
      (P.refinement Q).coverA (MonoidHom.id G) (P.refinementSplitEquiv Q (0, Z)) := by
  rw [P.coverA_id, (P.refinement Q).coverA_id]
  congr 1
  ext
  simp

theorem refinementZeroLeviEquiv_symm_coverMIdHom
    (m : (P.refinement Q).coverM (MonoidHom.id G))
    (mQ : Q.coverM (MonoidHom.id P.zeroLeviSubgroup))
    (h : (m : G) = ((mQ : P.zeroLeviSubgroup) : G)) :
    (P.refinementZeroLeviEquiv Q).symm ((P.refinement Q).coverMIdHom m) = Q.coverMIdHom mQ :=
  Subtype.ext (Subtype.ext h)

theorem coe_mem_refinement_coverN_id (n : Q.coverN (MonoidHom.id P.zeroLeviSubgroup)) :
    ((n : P.zeroLeviSubgroup) : G) ∈ (P.refinement Q).coverN (MonoidHom.id G) := by
  rw [coverN_id]
  apply P.map_nilradicalSubgroup_le_refinement Q
  refine ⟨n, ?_, rfl⟩
  rw [← Q.coverN_id]
  exact n.2

/-! ### The level sections -/

variable {P Q} in
/-- **The level section** at `g ∈ G`: a smooth vector `f` of the induced representation of the
refinement `P'` restricts, along the translate `g M_P`, to the smooth vector
`m ↦ f(g m)` of the induced representation of `M_P` from `Q`. -/
def levelSection (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) (νQ : Q.ComplexDual)
    (νP : P.ComplexDual) (g : G) :
    (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
        (P.parabolicRefinementParameter Q νQ νP) →ₗ[ℂ]
      Q.normalizedInductionSmooth σ νQ where
  toFun f := ⟨fun m => f.1 (g * (m : G)), by
    refine ⟨?_, ?_⟩
    · obtain ⟨D, hD₀, hDc, hDd⟩ := f.2.1
      refine ⟨fun w m => D (w.map P.zeroLeviLieInclusion) (g * (m : G)), ?_, ?_, ?_⟩
      · simp only [List.map_nil, hD₀]
        rfl
      · exact fun w => (hDc _).comp (continuous_const.mul continuous_subtype_val)
      · intro X w m
        have h := hDd (P.zeroLeviLieInclusion X) (w.map P.zeroLeviLieInclusion) (g * (m : G))
        simp only [List.map_cons, Subgroup.coe_mul, ← mul_assoc,
          P.coe_zeroLevi_coverOneParameter_id]
        exact h
    · intro m mQ X n
      have hmQ : ((mQ : P.zeroLeviSubgroup) : G) ∈ (P.refinement Q).coverM (MonoidHom.id G) :=
        P.coe_mem_refinement_zeroLeviSubgroup Q mQ.2
      have hf := f.2.2 (g * (m : G)) ⟨_, hmQ⟩ (P.refinementSplitEquiv Q (X, 0))
        ⟨_, P.coe_mem_refinement_coverN_id Q n⟩
      rw [parabolicRefinementParameter_apply, map_zero, add_zero, P.rho_refinement Q X 0,
        map_zero, add_zero, ← P.coe_coverA_id_refinement_left Q] at hf
      have hrep : (P.refinement Q).idCoverRep (P.refinementCoefficient Q σ) ⟨_, hmQ⟩⁻¹ =
          Q.idCoverRep σ mQ⁻¹ := by
        simp only [idCoverRep, MonoidHom.comp_apply, refinementCoefficient_action, map_inv]
        rw [P.refinementZeroLeviEquiv_symm_coverMIdHom Q _ mQ rfl]
      show f.1 (g * ((m * mQ * Q.coverA _ X * n : P.zeroLeviSubgroup) : G)) = _
      simp only [Subgroup.coe_mul, ← mul_assoc]
      rw [← hrep]
      exact hf⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {P Q} in
@[simp]
theorem levelSection_apply (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (νP : P.ComplexDual) (g : G)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP)) (m : P.zeroLeviSubgroup) :
    (levelSection σ νQ νP g f).1 m = f.1 (g * (m : G)) :=
  rfl

variable {P Q} in
/-- The covariance of the level sections under `M_P A_P N_P`: for `m ∈ M_P`, `X ∈ 𝔞_P` and
`n ∈ N_P`, the level section at `g m exp(X) n` is `e^{-(ν_P + ρ_P)(X)}` times the left
translate by `m⁻¹` of the level section at `g`. -/
theorem levelSection_mul (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (νP : P.ComplexDual) (g : G)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP))
    (m : P.zeroLeviSubgroup) (X : P.splitPart) {n : G} (hn : n ∈ P.nilradicalSubgroup) :
    levelSection σ νQ νP (g * m * P.coverA (MonoidHom.id G) X * n) f =
      Complex.exp (-(νP X + (P.rho X : ℂ))) •
        Q.normalizedInductionTranslation σ νQ m⁻¹ (levelSection σ νQ νP g f) := by
  apply Subtype.ext
  funext x
  change f.1 (g * m * P.coverA (MonoidHom.id G) X * n * x) =
    Complex.exp (-(νP X + (P.rho X : ℂ))) • f.1 (g * ((m⁻¹⁻¹ * x : P.zeroLeviSubgroup) : G))
  have hn' : (x : G)⁻¹ * n * x ∈ (P.refinement Q).coverN (MonoidHom.id G) := by
    rw [coverN_id]
    exact P.nilradicalSubgroup_le_refinement Q (P.inv_mul_mul_mem_nilradicalSubgroup x hn)
  have hf := f.2.2 (g * m * x) 1 (P.refinementSplitEquiv Q (0, X)) ⟨_, hn'⟩
  rw [parabolicRefinementParameter_apply, map_zero, zero_add, P.rho_refinement Q 0 X,
    map_zero, zero_add, ← P.coverA_id_refinement_right Q] at hf
  simp only [inv_one, map_one, OneMemClass.coe_one, mul_one, one_apply_eq_self] at hf
  have hc := (P.commute_coverA_id x X).eq
  have hg : g * m * P.coverA (MonoidHom.id G) X * n * x =
      g * m * x * P.coverA (MonoidHom.id G) X * ((x : G)⁻¹ * n * x) := by
    rw [mul_assoc (g * m : G) (x : G), hc]
    group
  rw [hg, inv_inv, Subgroup.coe_mul, ← mul_assoc g (m : G) (x : G)]
  exact hf

/-! ### Smoothness with values in a closed subspace -/

/-- A function with values in a closed subspace `S` of a normed space, whose iterated right
derivatives exist in the ambient space, is smooth with values in `S`: every iterated derivative
is a limit of difference quotients of elements of `S`. -/
theorem isSmoothAlong_of_isClosed {H ι B : Type*} [Group H] [TopologicalSpace H]
    [NormedAddCommGroup B] [NormedSpace ℂ B] (γ : ι → Multiplicative ℝ →* H)
    (S : Submodule ℂ B) (hS : IsClosed (S : Set B)) (D : List ι → H → B)
    (hc : ∀ w, Continuous (D w))
    (hd : ∀ X w g, HasDerivAt (fun t : ℝ => D w (g * γ X (ofAdd t))) (D (X :: w) g) 0)
    (F : H → S) (h₀ : ∀ g, (F g : B) = D [] g) :
    IsSmoothAlong γ F := by
  have hm (w : List ι) (g : H) : D w g ∈ S := by
    induction w generalizing g with
    | nil =>
        rw [← h₀]
        exact (F g).2
    | cons X w ih =>
        refine hS.mem_of_tendsto (hd X w g).tendsto_slope_zero (Eventually.of_forall fun t => ?_)
        exact S.smul_of_tower_mem t⁻¹ (S.sub_mem (ih _) (ih _))
  refine ⟨fun w g => ⟨D w g, hm w g⟩, funext fun g => Subtype.ext (h₀ g).symm,
    fun w => (hc w).subtype_mk (hm w), fun X w g => ?_⟩
  exact hasDerivAt_iff_tendsto_slope_zero.2 (tendsto_subtype_rng.2 (hd X w g).tendsto_slope_zero)

/-! ### The stage sections -/

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {P Q} in
theorem embed_levelSection_mul (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (νP : P.ComplexDual) (g : G)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP))
    (m : P.zeroLeviSubgroup) (X : P.splitPart) {n : G} (hn : n ∈ P.nilradicalSubgroup) :
    Q.normalizedInductionEmbed σ νQ
        (levelSection σ νQ νP (g * m * P.coverA (MonoidHom.id G) X * n) f) =
      Complex.exp (-(νP X + (P.rho X : ℂ))) • Q.normalizedInductionEmbed σ νQ
        (Q.normalizedInductionTranslation σ νQ m⁻¹ (levelSection σ νQ νP g f)) := by
  rw [levelSection_mul σ νQ νP g f m X hn, map_smul]

variable {P Q} in
theorem stagesSection_mem (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (νP : P.ComplexDual)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP)) :
    (fun g => Q.normalizedInductionEmbed σ νQ (levelSection σ νQ νP g f) :
        G → (Q.normalizedInduction σ νQ).Space) ∈
      P.normalizedInductionSmooth (Q.normalizedInduction σ νQ) νP := by
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hD₀, hDc, hDd⟩ := f.2.1
    have hj : Continuous (fun k : P.zeroLevi.maximalCompact => ((k : P.zeroLeviSubgroup) : G)) :=
      continuous_subtype_val.comp continuous_subtype_val
    let W := fun v => coverTranslatedRightWord R (MonoidHom.id G) (isFiniteCentralCover_id G)
      D hDc hDd hj v []
    let T := (ContinuousMap.toLp (E := σ.Space) 2 P.zeroLevi.maximalCompactHaar ℂ).restrictScalars ℝ
    refine isSmoothAlong_of_isClosed (R.coverOneParameter (MonoidHom.id G))
      (Q.normalizedInductionSpace σ νQ)
      (LinearMap.range (Q.normalizedInductionRestrict σ νQ)).isClosed_topologicalClosure
      (fun v g => T (W v g)) (fun v => T.continuous.comp (W v).continuous)
      (fun X v g => T.hasFDerivAt.comp_hasDerivAt 0
        (hasDerivAt_coverTranslatedRightWord R _ (isFiniteCentralCover_id G) D hDc hDd hj X v [] g))
      _ (fun g => ?_)
    rw [coe_normalizedInductionEmbed]
    show ContinuousMap.toLp (E := σ.Space) 2 P.zeroLevi.maximalCompactHaar ℂ
        (Q.normalizedInductionCompactRestriction σ νQ (levelSection σ νQ νP g f)) =
      ContinuousMap.toLp (E := σ.Space) 2 P.zeroLevi.maximalCompactHaar ℂ (W [] g)
    refine congrArg _ (ContinuousMap.ext fun k => ?_)
    change f.1 _ = D [] _
    rw [hD₀]
  · intro g m X n
    have hn : (n : G) ∈ P.nilradicalSubgroup := by
      rw [← P.coverN_id]
      exact n.2
    have h1 := embed_levelSection_mul σ νQ νP g f (P.coverMIdHom m) X hn
    rw [← normalizedInduction_action_embed] at h1
    exact h1

variable {P Q} in
/-- **The stage section**: a smooth vector `f` of the induced representation of the refinement
gives the smooth vector `g ↦ (m ↦ f(g m))` of the representation of `G` induced from `P` and the
representation of `M_P` induced from `Q`. -/
def stagesSection (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (νP : P.ComplexDual) :
    (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
        (P.parabolicRefinementParameter Q νQ νP) →ₗ[ℂ]
      P.normalizedInductionSmooth (Q.normalizedInduction σ νQ) νP where
  toFun f := ⟨_, stagesSection_mem σ νQ νP f⟩
  map_add' f₁ f₂ := Subtype.ext (funext fun g => by
    have h := map_add (Q.normalizedInductionEmbed σ νQ ∘ₗ levelSection σ νQ νP g) f₁ f₂
    exact h)
  map_smul' c f := Subtype.ext (funext fun g => by
    have h := map_smul (Q.normalizedInductionEmbed σ νQ ∘ₗ levelSection σ νQ νP g) c f
    exact h)

variable {P Q} in
@[simp]
theorem stagesSection_apply (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (νP : P.ComplexDual)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP)) (g : G) :
    (stagesSection σ νQ νP f).1 g = Q.normalizedInductionEmbed σ νQ (levelSection σ νQ νP g f) :=
  rfl

variable {P Q} in
/-- The stage section intertwines the left translations of `G`. -/
theorem stagesSection_translation (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup)
    (νQ : Q.ComplexDual) (νP : P.ComplexDual) (g : G)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP)) :
    stagesSection σ νQ νP ((P.refinement Q).normalizedInductionTranslation _ _ g f) =
      P.normalizedInductionTranslation (Q.normalizedInduction σ νQ) νP g
        (stagesSection σ νQ νP f) := by
  apply Subtype.ext
  funext x
  have h : levelSection σ νQ νP x ((P.refinement Q).normalizedInductionTranslation _ _ g f) =
      levelSection σ νQ νP (g⁻¹ * x) f :=
    Subtype.ext (funext fun m => by
      change f.1 (g⁻¹ * (x * (m : G))) = f.1 (g⁻¹ * x * m)
      rw [mul_assoc])
  exact congrArg (Q.normalizedInductionEmbed σ νQ) h

end ParabolicPair

end Langlands.RealReductive
