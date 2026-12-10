import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockHarishChandra
import Langlands.Representation.RealReductive.RightRegularFrechet
import Langlands.Representation.RankinSelberg.LastRowCompactOrbitProof

/-!
# Block functions as smooth vectors of the right regular representation

For a real reductive group structure `R` on `GL_n(F)`, `F = ℝ` or `ℂ`, with maximal compact
subgroup the unitary matrices and the identity map to units, the module shows that the
`K`-finite functions of a block `b` lie in the Harish-Chandra space of the right regular
representation `rightRegularFrechet` on `C(GL_n(F), ℂ)` (`Block.toRegular`), and that this
injective linear map intertwines the action of `K` and the derivatives of `𝔤` of the block with
those of the right regular representation (`Block.toRegular_gkRep`, `Block.toRegular_gkLie`).
It also packages the orbit functionals `Λ_θ` as continuous linear functionals on
`C(GL_n(F), ℂ)` (`orbitFunctionalCLM`). See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct Topology Manifold ContDiff
open Filter

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

local instance unitaryCompactSpaceBSV {F : Type} [RCLike F] {n : ℕ} :
    CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n

local instance matrixLocallyCompactBSV {F : Type} [RCLike F] {n : ℕ} :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))

local instance glLocallyCompactBSV {F : Type} [RCLike F] {n : ℕ} :
    LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace

local instance matrixSecondCountableBSV {F : Type} [RCLike F] {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))

local instance glSecondCountableBSV {F : Type} [RCLike F] {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology

section DiffQuot

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- If `s ↦ f(p E(s))` has derivative `φ(p E(t))` at every `t` and every `p`, for a
continuous curve `E` through `1` and continuous `f`, `φ`, then the difference quotients
`t⁻¹ (f(· E(t)) - f)` tend to `φ` uniformly on compact sets. -/
theorem tendsto_diffQuot_compactOpen {f φ : C(G, ℂ)} {E : ℝ → G} (hE : Continuous E)
    (hE0 : E 0 = 1) (hd : ∀ (p : G) (t : ℝ), HasDerivAt (fun s => f (p * E s)) (φ (p * E t)) t) :
    Tendsto (fun t : ℝ => (t⁻¹ : ℂ) • (f.comp ⟨(· * E t), continuous_id.mul continuous_const⟩ - f))
      (𝓝[≠] 0) (𝓝 φ) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hP : ∀ p ∈ K, ∀ᶠ z : ℝ × G in 𝓝 ((0 : ℝ), p), ‖φ (z.2 * E z.1) - φ z.2‖ < ε / 2 := by
    intro p _
    have hc : Continuous fun z : ℝ × G => φ (z.2 * E z.1) - φ z.2 :=
      (φ.continuous.comp (continuous_snd.mul (hE.comp continuous_fst))).sub
        (φ.continuous.comp continuous_snd)
    have hev := hc.continuousAt (x := ((0 : ℝ), p)) |>.eventually
      (Metric.ball_mem_nhds _ (half_pos hε))
    filter_upwards [hev] with z hz
    rw [hE0, mul_one, sub_self, dist_zero_right] at hz
    exact hz
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff.mp
    (hK.eventually_forall_of_forall_eventually (P := fun s q => ‖φ (q * E s) - φ q‖ < ε / 2) hP)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin]
    with t ht ht0
  intro p hp
  have hderiv : ∀ s ∈ Metric.ball (0 : ℝ) δ,
      HasDerivWithinAt (fun s : ℝ => f (p * E s) - (s : ℂ) * φ p) (φ (p * E s) - φ p)
        (Metric.ball 0 δ) s := by
    intro s _
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * φ p) (φ p) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (φ p)
    exact ((hd p s).sub h2).hasDerivWithinAt
  have hbound : ∀ s ∈ Metric.ball (0 : ℝ) δ, ‖φ (p * E s) - φ p‖ ≤ ε / 2 := fun s hs =>
    (hδK (Metric.mem_ball.mp hs) p hp).le
  have key := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (Metric.mem_ball_self hδ) ht
  simp only [hE0, mul_one, Complex.ofReal_zero, zero_mul, sub_zero, Real.norm_eq_abs] at key
  have ht0' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have htpos : 0 < |t| := abs_pos.mpr ht0
  have heq : φ p - (t : ℂ)⁻¹ * (f (p * E t) - f p) =
      -(t : ℂ)⁻¹ * (f (p * E t) - t * φ p - f p) := by
    field_simp
    ring
  rw [dist_eq_norm]
  simp only [ContinuousMap.smul_apply, ContinuousMap.sub_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk, smul_eq_mul]
  rw [heq, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  calc |t|⁻¹ * ‖f (p * E t) - t * φ p - f p‖ ≤ |t|⁻¹ * (ε / 2 * |t|) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end DiffQuot

section Exp

variable {F : Type} [RCLike F] {n : ℕ} [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
  (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (Langlands.GeneralLinear n F))
  (hU : ∀ g, R.toUnits g = g)

open scoped Matrix.Norms.Operator in
include hU in
/-- Along the one-parameter subgroup `s ↦ exp(s Y)` of `R`, the derivative of
`s ↦ f(p exp(s Y))` at `t` is `(R(Y) f)(p exp(t Y))`. -/
theorem hasDerivAt_mul_exp {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (p : Langlands.GeneralLinear n F)
    (Y : R.lieAlgebra) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (p * R.exp (s • Y)))
      (rightDerivative (matrixModel F n) (Y : Matrix (Fin n) (Fin n) F) f
        (p * R.exp (t • Y))) t := by
  set M : Matrix (Fin n) (Fin n) F := (Y : Matrix (Fin n) (Fin n) F)
  have hexp : ∀ s : ℝ, ((R.exp (s • Y) : Langlands.GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) = NormedSpace.exp (s • M) := by
    intro s
    have h := R.coe_toUnits_exp (s • Y)
    simp only [hU] at h
    exact h
  have hc : HasDerivAt (fun s : ℝ => (p : Matrix (Fin n) (Fin n) F) * NormedSpace.exp (s • M))
      ((p : Matrix (Fin n) (Fin n) F) * (M * NormedSpace.exp (t • M))) t :=
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t).const_mul _
  have hfun : (fun s : ℝ => f (p * R.exp (s • Y))) =
      unitsExtension f ∘ fun s => (p : Matrix (Fin n) (Fin n) F) * NormedSpace.exp (s • M) := by
    funext s
    rw [Function.comp_apply, ← hexp, ← Units.val_mul, unitsExtension_val]
  have hd : HasFDerivAt (unitsExtension f)
      (fderiv ℝ (unitsExtension f) ((p : Matrix (Fin n) (Fin n) F) * NormedSpace.exp (t • M)))
      ((p : Matrix (Fin n) (Fin n) F) * NormedSpace.exp (t • M)) := by
    rw [← hexp, ← Units.val_mul]
    exact (differentiableAt_unitsExtension hf (Units.isUnit _)).hasFDerivAt
  have hcomm : M * NormedSpace.exp (t • M) = NormedSpace.exp (t • M) * M :=
    ((Commute.refl M).smul_right t).exp_right.eq
  rw [hfun, rightDerivative_eq_fderiv hf, Units.val_mul, hexp, mul_assoc, ← hcomm]
  exact hd.comp_hasDerivAt t hc

end Exp

section GenericSmooth

variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (π : FrechetRepresentation.{0, 0} G)

/-- A set of vectors closed under taking derivatives, each derivative existing, consists of
smooth vectors. -/
theorem subset_smoothVectorsFrechet {S : Set π.Space}
    (hS : ∀ v ∈ S, ∀ X : R.lieAlgebra, ∃ w ∈ S, HasLieDerivativeFrechet R π X v w) :
    S ⊆ smoothVectorsFrechet R π := by
  intro v hv
  have hit : ∀ Xs : List R.lieAlgebra, iteratedLieDerivativeFrechet R π Xs v ∈ S := by
    intro Xs
    induction Xs with
    | nil => exact hv
    | cons X Xs ih =>
      obtain ⟨w, hw, hvw⟩ := hS _ ih X
      rw [iteratedLieDerivativeFrechet_cons, hvw.lieDerivativeFrechet_eq]
      exact hw
  intro Xs
  refine ⟨fun X => ?_, ?_⟩
  · obtain ⟨w, _, hvw⟩ := hS _ (hit Xs) X
    rw [iteratedLieDerivativeFrechet_cons, hvw.lieDerivativeFrechet_eq]
    exact hvw
  · exact π.continuous_action.comp (continuous_id.prodMk continuous_const)

end GenericSmooth

section BlockSmooth

open scoped Matrix.Norms.Operator

variable {F : Type} [RCLike F] {n : ℕ} [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
  (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (Langlands.GeneralLinear n F))
  (hU : ∀ g, R.toUnits g = g)

include hU in
theorem exp_smul_zero (Y : R.lieAlgebra) : R.exp ((0 : ℝ) • Y) = 1 := by
  apply Units.ext
  have h := R.coe_toUnits_exp ((0 : ℝ) • Y)
  simp only [hU] at h
  rw [h, Units.val_one]
  simp

theorem continuous_exp_smul (Y : R.lieAlgebra) : Continuous fun s : ℝ => R.exp (s • Y) :=
  R.continuous_exp.comp (Continuous.subtype_mk (continuous_id.smul continuous_const) _)

include hU in
/-- For smooth `f` with smooth right derivative `R(Y) f`, the derivative of `f` in the right
regular representation on `C(G, ℂ)` along `Y` is `R(Y) f`. -/
theorem hasLieDerivativeFrechet_rightRegular {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f) (Y : R.lieAlgebra)
    (hRf : ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞
      (rightDerivative (matrixModel F n) (Y : Matrix (Fin n) (Fin n) F) f)) :
    HasLieDerivativeFrechet R (rightRegularFrechet (Langlands.GeneralLinear n F)) Y
      (⟨f, hf.continuous⟩ : C(Langlands.GeneralLinear n F, ℂ))
      (⟨_, hRf.continuous⟩ : C(Langlands.GeneralLinear n F, ℂ)) := by
  have h := tendsto_diffQuot_compactOpen (f := ⟨f, hf.continuous⟩) (φ := ⟨_, hRf.continuous⟩)
    (continuous_exp_smul R Y) (exp_smul_zero R hU Y)
    (fun p t => hasDerivAt_mul_exp R hU hf p Y t)
  refine Tendsto.congr' (Eventually.of_forall fun t => ?_) h
  refine ContinuousMap.ext fun p => ?_
  change (t : ℂ)⁻¹ * (f (p * R.exp (t • Y)) - f p) =
    (algebraMap ℝ ℂ t⁻¹) * (f (p * R.exp (t • Y)) - f p)
  rw [Complex.coe_algebraMap, Complex.ofReal_inv]

variable (V : Submodule ℂ (Langlands.GeneralLinear n F → ℂ))
  (hV : ∀ f ∈ V, ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f)
  (hVX : ∀ (X : Matrix (Fin n) (Fin n) F), ∀ f ∈ V, rightDerivative (matrixModel F n) X f ∈ V)

include hU hV hVX in
theorem mem_smoothVectorsFrechet_rightRegular (v : C(Langlands.GeneralLinear n F, ℂ))
    (hv : (v : Langlands.GeneralLinear n F → ℂ) ∈ V) :
    v ∈ smoothVectorsFrechet R (rightRegularFrechet (Langlands.GeneralLinear n F)) := by
  let S : Set (rightRegularFrechet (Langlands.GeneralLinear n F)).Space :=
    {v : C(Langlands.GeneralLinear n F, ℂ) | (v : Langlands.GeneralLinear n F → ℂ) ∈ V}
  refine subset_smoothVectorsFrechet R (rightRegularFrechet _) (S := S)
    (fun (w : C(Langlands.GeneralLinear n F, ℂ)) hw Y => ?_) hv
  have hw' : (w : Langlands.GeneralLinear n F → ℂ) ∈ V := hw
  exact ⟨(⟨_, (hV _ (hVX (Y : Matrix (Fin n) (Fin n) F) _ hw')).continuous⟩ :
      C(Langlands.GeneralLinear n F, ℂ)), hVX _ _ hw',
    hasLieDerivativeFrechet_rightRegular R hU (hV _ hw') Y (hV _ (hVX _ _ hw'))⟩

include hU hVX in
theorem lieDerivativeFrechet_rightRegular {f : Langlands.GeneralLinear n F → ℂ}
    (hf : f ∈ V) (Y : R.lieAlgebra) :
    lieDerivativeFrechet R (rightRegularFrechet (Langlands.GeneralLinear n F)) Y
        (⟨f, (hV f hf).continuous⟩ : C(Langlands.GeneralLinear n F, ℂ)) =
      (⟨rightDerivative (matrixModel F n) (Y : Matrix (Fin n) (Fin n) F) f,
        (hV _ (hVX (Y : Matrix (Fin n) (Fin n) F) f hf)).continuous⟩ :
          C(Langlands.GeneralLinear n F, ℂ)) :=
  (hasLieDerivativeFrechet_rightRegular R hU (hV f hf) Y (hV _ (hVX _ _ hf))).lieDerivativeFrechet_eq

variable (hK : ∀ g, g ∈ R.maximalCompact ↔ g ∈ unitaryCompact F n)

include hK in
theorem kFinite_mem_kFiniteVectors_rightRegular {f : Langlands.GeneralLinear n F → ℂ}
    (hf : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F))
      (unitaryCompact F n)) (hc : Continuous f) :
    (⟨f, hc⟩ : C(Langlands.GeneralLinear n F, ℂ)) ∈
      kFiniteVectors (rightRegularFrechet (Langlands.GeneralLinear n F)).linearRepresentation
        R.maximalCompact := by
  rw [mem_kFiniteVectors_iff] at hf ⊢
  set S1 := Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
    (rightRegularFrechet (Langlands.GeneralLinear n F)).linearRepresentation
      (k : Langlands.GeneralLinear n F) (⟨f, hc⟩ : C(Langlands.GeneralLinear n F, ℂ)))
  let L : C(Langlands.GeneralLinear n F, ℂ) →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ) :=
    ContinuousMap.coeFnLinearMap ℂ
  have hinj : Function.Injective L := DFunLike.coe_injective
  have hle : S1.map L ≤ Submodule.span ℂ (Set.range fun k : unitaryCompact F n =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) (k : Langlands.GeneralLinear n F) f) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨⟨k, (hK k).mp k.2⟩, rfl⟩
  have : FiniteDimensional ℂ (S1.map L) := Submodule.finiteDimensional_of_le hle
  exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective L hinj S1).symm

end BlockSmooth

section BlockMap

open scoped Matrix.Norms.Operator

variable {F : Type} [RCLike F] {n : ℕ} [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
  (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (Langlands.GeneralLinear n F))
  (hK : ∀ g, g ∈ R.maximalCompact ↔ g ∈ unitaryCompact F n)
  (hU : ∀ g, R.toUnits g = g) (b : Block F n)

/-- The `K`-finite functions of a block, as vectors of the Harish-Chandra space of the right
regular representation on `C(G, ℂ)`. -/
def Block.toRegular : b.KFinite →ₗ[ℂ] harishChandraSpace R
    (rightRegularFrechet (Langlands.GeneralLinear n F)) where
  toFun v := ⟨(⟨v, (b.smooth _ v.2.1).continuous⟩ : C(Langlands.GeneralLinear n F, ℂ)),
    kFinite_mem_kFiniteVectors_rightRegular R hK v.2.2 _,
    mem_smoothVectorsFrechet_rightRegular R hU b.space b.smooth b.derivative _ v.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Block.toRegular_injective : Function.Injective (b.toRegular R hK hU) := fun _ _ h =>
  Subtype.ext (congrArg (fun z : harishChandraSpace R
    (rightRegularFrechet (Langlands.GeneralLinear n F)) => ContinuousMap.toFun z.1) h)

theorem Block.toRegular_gkRep (k : R.maximalCompact) (v : b.KFinite) :
    ((b.toRegular R hK hU (b.gkRep (toUnitaryMatrix R hK k) v) :
        (rightRegularFrechet (Langlands.GeneralLinear n F)).Space)) =
      (rightRegularFrechet (Langlands.GeneralLinear n F)).action (k : Langlands.GeneralLinear n F)
        (b.toRegular R hK hU v) := by
  refine ContinuousMap.ext fun x => ?_
  change ((b.gkRep (toUnitaryMatrix R hK k) v : b.KFinite) : Langlands.GeneralLinear n F → ℂ) x =
    (v : Langlands.GeneralLinear n F → ℂ) (x * k)
  have hk : Unitary.toUnits (toUnitaryMatrix R hK k) = (k : Langlands.GeneralLinear n F) :=
    Units.ext rfl
  rw [Block.gkRep, kFiniteRep_apply_coe, hk]
  rfl

theorem Block.toRegular_gkLie (Y : R.lieAlgebra) (v : b.KFinite) :
    ((b.toRegular R hK hU (b.gkLie (complexInclusion R ((1 : ℂ) ⊗ₜ[ℝ] Y)) v) :
        (rightRegularFrechet (Langlands.GeneralLinear n F)).Space)) =
      lieDerivativeFrechet R (rightRegularFrechet (Langlands.GeneralLinear n F)) Y
        (b.toRegular R hK hU v) := by
  have h := lieDerivativeFrechet_rightRegular R hU b.space b.smooth b.derivative v.2.1 Y
  refine Eq.trans ?_ h.symm
  refine ContinuousMap.ext fun x => ?_
  change ((b.gkLie (complexInclusion R ((1 : ℂ) ⊗ₜ[ℝ] Y)) v : b.KFinite) :
    Langlands.GeneralLinear n F → ℂ) x = _
  rw [complexInclusion_tmul, Block.gkLie, kFiniteLie_one_tmul_apply_coe]
  rfl

end BlockMap

section OrbitCLM

variable {F : Type} [RCLike F] {n : ℕ} [MeasurableSpace (unitaryCompact F n)]
  [BorelSpace (unitaryCompact F n)] (μK : MeasureTheory.Measure (unitaryCompact F n))
  [MeasureTheory.IsFiniteMeasure μK]

omit [BorelSpace (unitaryCompact F n)] [MeasureTheory.IsFiniteMeasure μK] in
theorem integrable_continuous_unitaryCompact [BorelSpace (unitaryCompact F n)]
    [MeasureTheory.IsFiniteMeasure μK] {f : unitaryCompact F n → ℂ} (hf : Continuous f) :
    MeasureTheory.Integrable f μK :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Integration against `ξ` on the compact group `K`, as a continuous linear functional on
`C(K, ℂ)`. -/
def compactIntegralCLM (ξ : C(unitaryCompact F n, ℂ)) : C(unitaryCompact F n, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ k, ξ k * ψ k ∂μK
      map_add' := fun ψ₁ ψ₂ => by
        simp only [ContinuousMap.add_apply, mul_add]
        exact MeasureTheory.integral_add
          (integrable_continuous_unitaryCompact μK (ξ.continuous.mul ψ₁.continuous))
          (integrable_continuous_unitaryCompact μK (ξ.continuous.mul ψ₂.continuous))
      map_smul' := fun c ψ => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        funext k
        ring }
    (‖ξ‖ * μK.real Set.univ) fun ψ => by
      change ‖∫ k, ξ k * ψ k ∂μK‖ ≤ ‖ξ‖ * μK.real Set.univ * ‖ψ‖
      have h := MeasureTheory.norm_integral_le_of_norm_le_const (μ := μK) (C := ‖ξ‖ * ‖ψ‖)
        (f := fun k => ξ k * ψ k) (Filter.Eventually.of_forall fun k => by
          rw [norm_mul]
          exact mul_le_mul (ξ.norm_coe_le_norm k) (ψ.norm_coe_le_norm k) (norm_nonneg _)
            (norm_nonneg _))
      calc _ ≤ ‖ξ‖ * ‖ψ‖ * μK.real Set.univ := h
        _ = _ := by ring

theorem compactIntegralCLM_apply (ξ ψ : C(unitaryCompact F n, ℂ)) :
    compactIntegralCLM μK ξ ψ = ∫ k, ξ k * ψ k ∂μK :=
  rfl

/-- The orbit integral `φ ↦ ∫_K ξ(k) φ(y k) dk` as a continuous linear functional on
`C(G, ℂ)` with the compact-open topology. -/
def orbitIntegralCLM (y : Langlands.GeneralLinear n F) (ξ : C(unitaryCompact F n, ℂ)) :
    C(Langlands.GeneralLinear n F, ℂ) →L[ℂ] ℂ :=
  (compactIntegralCLM μK ξ).comp
    ({ toFun := fun φ => φ.comp ⟨fun k => y * (k : Langlands.GeneralLinear n F),
        continuous_const.mul continuous_subtype_val⟩
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       cont := ContinuousMap.continuous_precomp _ } :
      C(Langlands.GeneralLinear n F, ℂ) →L[ℂ] C(unitaryCompact F n, ℂ))

/-- The orbit functional `Λ_θ` as a continuous linear functional on `C(G, ℂ)`. -/
def orbitFunctionalCLM (θ : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ)) :
    C(Langlands.GeneralLinear n F, ℂ) →L[ℂ] ℂ :=
  ∑ y ∈ θ.support, orbitIntegralCLM μK y (θ y)

theorem orbitFunctionalCLM_apply (θ : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ))
    (φ : C(Langlands.GeneralLinear n F, ℂ)) :
    orbitFunctionalCLM μK θ φ = orbitFunctional μK θ φ := by
  rw [orbitFunctionalCLM, sum_apply]
  rfl

end OrbitCLM

end Langlands.NormalizedIntertwining.Archimedean
