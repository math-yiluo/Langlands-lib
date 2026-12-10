import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.InductionStatementProof

/-! # Harish-Chandra spaces of orthogonal sums and of the compact picture -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

section KFinite

variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

/-- A linear map intertwining the actions of a subgroup `K` carries `K`-finite vectors to
`K`-finite vectors. -/
theorem map_mem_kFiniteVectors_of_intertwines_subgroup {ρ₁ : Representation ℂ G V}
    {ρ₂ : Representation ℂ G W} (f : V →ₗ[ℂ] W) (K : Subgroup G)
    (hf : ∀ (k : K) x, f (ρ₁ k x) = ρ₂ k (f x)) {v : V}
    (hv : v ∈ Langlands.Archimedean.kFiniteVectors ρ₁ K) :
    f v ∈ Langlands.Archimedean.kFiniteVectors ρ₂ K := by
  have := (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mp hv
  refine (Langlands.Archimedean.mem_kFiniteVectors_iff _ _ _).mpr ?_
  have hr : Set.range (fun k : K => ρ₂ (k : G) (f v)) =
      f '' Set.range (fun k : K => ρ₁ (k : G) v) := by
    rw [← Set.range_comp]
    congr 1
    funext k
    exact (hf k v).symm
  rw [hr, Submodule.span_image]
  infer_instance

end KFinite

section OrthogonalSum

variable {G : Type*} [Group G] [TopologicalSpace G] {ι : Type*} [Fintype ι]
  {π : HilbertRepresentation G} {τ : ι → HilbertRepresentation G}
  (e : ∀ k, (τ k).Space →ₗᵢ[ℂ] π.Space)

/-- The component maps of a finite family of isometric embeddings: the adjoints of the
embeddings. -/
def orthogonalComponent (k : ι) : π.Space →L[ℂ] (τ k).Space :=
  ContinuousLinearMap.adjoint (e k).toContinuousLinearMap

omit [Fintype ι] in
theorem orthogonalComponent_apply_self (k : ι) (x : (τ k).Space) :
    orthogonalComponent e k (e k x) = x := by
  refine ext_inner_right ℂ fun y => ?_
  rw [orthogonalComponent, ContinuousLinearMap.adjoint_inner_left]
  exact (e k).inner_map_map x y

omit [Fintype ι] in
theorem orthogonalComponent_apply_of_ne
    (horth : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
    {k k' : ι} (h : k ≠ k') (x : (τ k').Space) : orthogonalComponent e k (e k' x) = 0 := by
  refine ext_inner_right ℂ fun y => ?_
  rw [orthogonalComponent, ContinuousLinearMap.adjoint_inner_left, inner_zero_left,
    LinearIsometry.coe_toContinuousLinearMap]
  exact horth k' k (Ne.symm h) x y

theorem orthogonalComponent_sum
    (horth : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
    (k : ι) (x : ∀ k, (τ k).Space) : orthogonalComponent e k (∑ k', e k' (x k')) = x k := by
  classical
  rw [map_sum, Finset.sum_eq_single k
    (fun k' _ hk' => orthogonalComponent_apply_of_ne e horth (Ne.symm hk') _) (by simp),
    orthogonalComponent_apply_self]

theorem exists_eq_sum_of_iSup_range_eq_top
    (hspan : (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤) (w : π.Space) :
    ∃ x : ∀ k, (τ k).Space, ∑ k, e k (x k) = w := by
  classical
  have hw : w ∈ ⨆ k ∈ (Finset.univ : Finset ι), LinearMap.range (e k).toLinearMap := by
    simp only [Finset.mem_univ, iSup_pos, hspan, Submodule.mem_top]
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ w).1 hw
  choose x hx using fun k => LinearMap.mem_range.1 (μ k).2
  exact ⟨x, by rw [← hμ]; exact Finset.sum_congr rfl fun k _ => hx k⟩

theorem sum_orthogonalComponent
    (horth : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
    (hspan : (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤) (w : π.Space) :
    ∑ k, e k (orthogonalComponent e k w) = w := by
  obtain ⟨x, rfl⟩ := exists_eq_sum_of_iSup_range_eq_top e hspan w
  simp only [orthogonalComponent_sum e horth]

/-- The component maps of an orthogonal decomposition into invariant subspaces intertwine. -/
theorem orthogonalComponent_intertwines
    (he : ∀ k g x, e k ((τ k).action g x) = π.action g (e k x))
    (horth : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
    (hspan : (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤) (k : ι) (g : G) (w : π.Space) :
    orthogonalComponent e k (π.action g w) = (τ k).action g (orthogonalComponent e k w) := by
  obtain ⟨x, rfl⟩ := exists_eq_sum_of_iSup_range_eq_top e hspan w
  rw [map_sum]
  simp only [← he]
  rw [orthogonalComponent_sum e horth, orthogonalComponent_sum e horth]

end OrthogonalSum

section OrthogonalSumHarishChandra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {ι : Type*} [Fintype ι]
  {π : HilbertRepresentation G} {τ : ι → HilbertRepresentation G}
  (e : ∀ k, (τ k).Space →ₗᵢ[ℂ] π.Space)
  (he : ∀ k g x, e k ((τ k).action g x) = π.action g (e k x))
  (horth : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
  (hspan : (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤)

/-- **The Harish-Chandra space of a finite orthogonal sum**: for isometric intertwining
embeddings `e k : τ k → π` with orthogonal images spanning `π`, the map `v ↦ ∑ k, e k (v k)`
is a linear equivalence from the product of the Harish-Chandra spaces of the `τ k` onto the
Harish-Chandra space of `π`; its inverse is given by the adjoints of the `e k`. -/
def orthogonalSumHarishChandraEquiv :
    (∀ k, harishChandraSpace R (τ k).toFrechet) ≃ₗ[ℂ] harishChandraSpace R π.toFrechet where
  toFun v := ∑ k, harishChandraSpaceMap R (e k).toContinuousLinearMap (he k) (v k)
  map_add' v w := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]
  invFun w k := harishChandraSpaceMap R (orthogonalComponent e k)
    (orthogonalComponent_intertwines e he horth hspan k) w
  left_inv v := by
    funext k
    apply Subtype.ext
    simp only [coe_harishChandraSpaceMap, Submodule.coe_sum]
    exact orthogonalComponent_sum e horth k fun k => (v k).1
  right_inv w := by
    apply Subtype.ext
    simp only [Submodule.coe_sum]
    exact sum_orthogonalComponent e horth hspan w.1

theorem coe_orthogonalSumHarishChandraEquiv_apply (v : ∀ k, harishChandraSpace R (τ k).toFrechet) :
    (orthogonalSumHarishChandraEquiv R e he horth hspan v).1 = ∑ k, e k (v k).1 := by
  change (∑ k, harishChandraSpaceMap R (e k).toContinuousLinearMap (he k) (v k)).1 = _
  rw [Submodule.coe_sum]
  rfl

theorem coe_orthogonalSumHarishChandraEquiv_symm_apply (w : harishChandraSpace R π.toFrechet)
    (k : ι) :
    ((orthogonalSumHarishChandraEquiv R e he horth hspan).symm w k).1 =
      orthogonalComponent e k w.1 :=
  rfl

end OrthogonalSumHarishChandra

section Admissible

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {π₁ π₂ : HilbertRepresentation G}
  (T : π₁.Space ≃ₗ[ℂ] π₂.Space)
  (hT : ∀ (k : R.maximalCompact) x, T (π₁.action k x) = π₂.action k (T x))
  (h₁ : IsAdmissibleLC π₁.action R.maximalCompact)
  (h₂ : IsAdmissibleLC π₂.action R.maximalCompact)

include hT h₁ h₂ in
theorem map_mem_harishChandraSpace_of_compact {x : π₁.Space}
    (hx : x ∈ harishChandraSpace R π₁.toFrechet) : T x ∈ harishChandraSpace R π₂.toFrechet := by
  rw [harishChandraSpace_eq_kFiniteVectors R π₂.toFrechet h₂]
  rw [harishChandraSpace_eq_kFiniteVectors R π₁.toFrechet h₁] at hx
  exact map_mem_kFiniteVectors_of_intertwines_subgroup T.toLinearMap R.maximalCompact hT hx

include hT in
theorem symm_apply_action_compact (k : R.maximalCompact) (x : π₂.Space) :
    T.symm (π₂.action k x) = π₁.action k (T.symm x) :=
  T.injective (by rw [LinearEquiv.apply_symm_apply, hT, LinearEquiv.apply_symm_apply])

/-- **Harish-Chandra spaces of admissible representations depend only on the action of `K`**:
a linear equivalence between two admissible Hilbert representations that commutes with the
actions of the maximal compact subgroup `K` restricts to a linear equivalence of their
Harish-Chandra spaces (both are the spaces of `K`-finite vectors). -/
def harishChandraSpaceEquivOfCompact :
    harishChandraSpace R π₁.toFrechet ≃ₗ[ℂ] harishChandraSpace R π₂.toFrechet where
  toFun x := ⟨T x.1, map_mem_harishChandraSpace_of_compact R T hT h₁ h₂ x.2⟩
  invFun y := ⟨T.symm y.1, map_mem_harishChandraSpace_of_compact R T.symm
    (symm_apply_action_compact R T hT) h₂ h₁ y.2⟩
  map_add' x y := Subtype.ext (map_add T x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul T c x.1)
  left_inv x := Subtype.ext (T.symm_apply_apply x.1)
  right_inv y := Subtype.ext (T.apply_symm_apply y.1)

@[simp] theorem coe_harishChandraSpaceEquivOfCompact (x : harishChandraSpace R π₁.toFrechet) :
    (harishChandraSpaceEquivOfCompact R T hT h₁ h₂ x).1 = T x.1 :=
  rfl

end Admissible

section CompactPicture

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

namespace ParabolicPair

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)

/-- The left translation `f ↦ f(k⁻¹ ·)` by `k ∈ K` on `L²(K, E)`. -/
def compactTranslation (k : R.maximalCompact) :
    Lp σ.Space 2 R.maximalCompactHaar →ₗᵢ[ℂ] Lp σ.Space 2 R.maximalCompactHaar :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => k⁻¹ * x)
    (measurePreserving_mul_left R.maximalCompactHaar k⁻¹)

/-- **`K` acts on the compact picture by left translation**: for `k ∈ K`, the operator of the
normalized induced representation `π_{σ,ν}` at `k` is the left translation by `k` on
`L²(K, E)`, whatever the parameter `ν`. -/
theorem coe_normalizedInduction_action_compact (ν : P.ComplexDual) (k : R.maximalCompact)
    (x : (P.normalizedInduction σ ν).Space) :
    ((P.normalizedInduction σ ν).action k x).1 = P.compactTranslation σ k x.1 := by
  let S := P.normalizedInductionSpace σ ν
  have hc₁ : Continuous fun x : S => ((P.normalizedInduction σ ν).action k x).1 :=
    continuous_subtype_val.comp ((P.normalizedInduction σ ν).action k).continuous
  have hc₂ : Continuous fun x : S => P.compactTranslation σ k x.1 :=
    (P.compactTranslation σ k).continuous.comp continuous_subtype_val
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer hc₁ hc₂
    (funext fun F => ?_)) x
  simp only [Function.comp_apply]
  erw [normalizedInduction_action_embed]
  rw [coe_normalizedInductionEmbed, coe_normalizedInductionEmbed]
  refine Lp.ext ?_
  have hmp := measurePreserving_mul_left R.maximalCompactHaar k⁻¹
  refine (P.coeFn_normalizedInductionRestrict σ ν _).trans ?_
  refine Filter.EventuallyEq.symm ((Lp.coeFn_compMeasurePreserving _ hmp).trans ?_)
  refine (hmp.quasiMeasurePreserving.ae_eq_comp
    (P.coeFn_normalizedInductionRestrict σ ν F)).trans ?_
  refine Filter.Eventually.of_forall fun y => ?_
  simp [Function.comp_apply, normalizedInductionTranslation_apply]

/-- The identity of the common compact picture: the spaces of `π_{σ,ν}` and `π_{σ,ν'}` are the
same closed subspace `normalizedInductionCompact σ` of `L²(K, E)`. -/
def normalizedInductionParameterEquiv (ν ν' : P.ComplexDual) :
    (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (P.normalizedInduction σ ν').Space :=
  LinearIsometryEquiv.ofEq _ _
    ((P.normalizedInductionSpace_eq_compact σ ν).trans
      (P.normalizedInductionSpace_eq_compact σ ν').symm)

@[simp] theorem coe_normalizedInductionParameterEquiv (ν ν' : P.ComplexDual)
    (x : (P.normalizedInduction σ ν).Space) :
    (P.normalizedInductionParameterEquiv σ ν ν' x).1 = x.1 :=
  rfl

/-- The identity of the compact picture commutes with the actions of `K`. -/
theorem normalizedInductionParameterEquiv_action_compact (ν ν' : P.ComplexDual)
    (k : R.maximalCompact) (x : (P.normalizedInduction σ ν).Space) :
    P.normalizedInductionParameterEquiv σ ν ν' ((P.normalizedInduction σ ν).action k x) =
      (P.normalizedInduction σ ν').action k (P.normalizedInductionParameterEquiv σ ν ν' x) := by
  apply Subtype.ext
  rw [coe_normalizedInductionParameterEquiv, coe_normalizedInduction_action_compact,
    coe_normalizedInduction_action_compact, coe_normalizedInductionParameterEquiv]

end ParabolicPair

end CompactPicture

end Langlands.RealReductive
