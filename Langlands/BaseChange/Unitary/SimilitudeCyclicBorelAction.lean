import Langlands.BaseChange.Unitary.SimilitudeCyclicActionContinuity
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.ActionLevel
import Langlands.BaseChange.Unitary.SimilitudeSphericalSeparation
import Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent
import Langlands.LocalField.CharZeroPadicRealization
import Langlands.LocalField.RingEquivTransport

/-! # Cyclic actions on Borel data induced by group automorphisms

See `SimilitudeCyclicBorelAction.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Group.RelativeWeyl

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries

universe u

variable {G : Type u} [Group G]

/-- The restriction of an automorphism to a subgroup that it preserves. -/
def restrictMulAut (θ : MulAut G) (H : Subgroup G) (hH : ∀ x, θ x ∈ H ↔ x ∈ H) :
    MulAut H where
  toFun x := ⟨θ x, (hH x).mpr x.property⟩
  invFun x := ⟨θ.symm x, (hH (θ.symm x)).mp (by simp)⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp

@[simp]
theorem restrictMulAut_apply (θ : MulAut G) (H : Subgroup G) (hH : ∀ x, θ x ∈ H ↔ x ∈ H)
    (x : H) : (restrictMulAut θ H hH x : G) = θ x :=
  rfl

@[simp]
theorem restrictMulAut_symm_apply (θ : MulAut G) (H : Subgroup G)
    (hH : ∀ x, θ x ∈ H ↔ x ∈ H) (x : H) :
    ((restrictMulAut θ H hH).symm x : G) = θ.symm x :=
  rfl

/-- The inverse of an automorphism preserving a subgroup preserves it. -/
theorem symm_mem_iff_of_mem_iff {θ : MulAut G} {H : Subgroup G}
    (hH : ∀ x, θ x ∈ H ↔ x ∈ H) (x : G) : θ.symm x ∈ H ↔ x ∈ H := by
  rw [← hH (θ.symm x)]
  simp

theorem mem_normalizer_of_mem_iff {θ : MulAut G} {M : Subgroup G}
    (hM : ∀ x, θ x ∈ M ↔ x ∈ M) {n : G} (hn : n ∈ normalizer M) : θ n ∈ normalizer M := by
  rw [Subgroup.mem_set_normalizer_iff] at hn ⊢
  intro h
  have e1 : h ∈ (M : Set G) ↔ θ.symm h ∈ (M : Set G) := by
    simp only [SetLike.mem_coe]
    exact (symm_mem_iff_of_mem_iff hM h).symm
  rw [e1, hn (θ.symm h)]
  simp only [SetLike.mem_coe]
  rw [← hM]
  simp

/-- An automorphism preserving `M` preserves its normalizer. -/
theorem normalizer_mem_iff_of_mem_iff {θ : MulAut G} {M : Subgroup G}
    (hM : ∀ x, θ x ∈ M ↔ x ∈ M) (n : G) : θ n ∈ normalizer M ↔ n ∈ normalizer M := by
  refine ⟨fun h => ?_, mem_normalizer_of_mem_iff hM⟩
  have := mem_normalizer_of_mem_iff (θ := θ.symm) (symm_mem_iff_of_mem_iff hM) h
  simpa using this

theorem mem_centralizer_of_mem_iff {θ : MulAut G} {M : Subgroup G}
    (hM : ∀ x, θ x ∈ M ↔ x ∈ M) {n : G} (hn : n ∈ centralizer M) :
    θ n ∈ centralizer M := by
  rw [Subgroup.mem_centralizer_iff] at hn ⊢
  intro h hh
  have hh' : θ.symm h ∈ M := (symm_mem_iff_of_mem_iff hM h).mpr hh
  have := congrArg θ (hn (θ.symm h) hh')
  simpa using this

/-- An automorphism preserving `M` preserves its centralizer. -/
theorem centralizer_mem_iff_of_mem_iff {θ : MulAut G} {M : Subgroup G}
    (hM : ∀ x, θ x ∈ M ↔ x ∈ M) (n : G) : θ n ∈ centralizer M ↔ n ∈ centralizer M := by
  refine ⟨fun h => ?_, mem_centralizer_of_mem_iff hM⟩
  have := mem_centralizer_of_mem_iff (θ := θ.symm) (symm_mem_iff_of_mem_iff hM) h
  simpa using this

/-- The automorphism of the normalizer of `M` induced by an automorphism preserving `M`. -/
abbrev normalizerMulAut (θ : MulAut G) (M : Subgroup G) (hM : ∀ x, θ x ∈ M ↔ x ∈ M) :
    MulAut (normalizer M) :=
  restrictMulAut θ (normalizer M) (normalizer_mem_iff_of_mem_iff hM)

/-- The automorphism of the relative Weyl quotient induced by an automorphism
preserving `M`. -/
def weylMulAut (θ : MulAut G) (M : Subgroup G) (hM : ∀ x, θ x ∈ M ↔ x ∈ M) :
    MulAut (Weyl M) :=
  QuotientGroup.congr (denominator M) (denominator M) (normalizerMulAut θ M hM) (by
    rw [Subgroup.map_equiv_eq_comap_symm]
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
    change θ.symm (x : G) ∈ centralizer M ↔ (x : G) ∈ centralizer M
    exact centralizer_mem_iff_of_mem_iff (θ := θ.symm) (symm_mem_iff_of_mem_iff hM) x)

@[simp]
theorem weylMulAut_mk (θ : MulAut G) (M : Subgroup G) (hM : ∀ x, θ x ∈ M ↔ x ∈ M)
    (n : normalizer M) :
    weylMulAut θ M hM (QuotientGroup.mk n) = QuotientGroup.mk (normalizerMulAut θ M hM n) :=
  rfl

/-- The automorphism intertwines the torus action with the induced Weyl action. -/
theorem weylMulAut_torusAction (θ : MulAut G) (M : Subgroup G) (hM : ∀ x, θ x ∈ M ↔ x ∈ M)
    (w : Weyl M) (t : M) :
    θ (torusAction M w t : G) =
      (torusAction M (weylMulAut θ M hM w) ⟨θ t, (hM t).mpr t.property⟩ : G) := by
  induction w using QuotientGroup.induction_on with
  | H n =>
    rw [weylMulAut_mk, torusAction_mk_apply, torusAction_mk_apply]
    simp

theorem restrictMulAut_pow_apply (θ : MulAut G) (H : Subgroup G) (hH : ∀ x, θ x ∈ H ↔ x ∈ H)
    (k : ℕ) (x : H) : ((restrictMulAut θ H hH ^ k) x : G) = (θ ^ k) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, restrictMulAut_apply, ih]

theorem restrictMulAut_pow_eq_one {θ : MulAut G} {H : Subgroup G} {hH : ∀ x, θ x ∈ H ↔ x ∈ H}
    {d : ℕ} (hθ : θ ^ d = 1) : restrictMulAut θ H hH ^ d = 1 := by
  ext x
  rw [restrictMulAut_pow_apply, hθ]
  rfl

/-- A finite-order automorphism mapping a subgroup into itself preserves it. -/
theorem mem_iff_of_mapsTo_of_pow_eq_one {θ : MulAut G} {d : ℕ} (hd : 0 < d) (hθ : θ ^ d = 1)
    {H : Subgroup G} (h : ∀ x ∈ H, θ x ∈ H) (x : G) : θ x ∈ H ↔ x ∈ H := by
  refine ⟨fun hx => ?_, h x⟩
  have hp (k : ℕ) : ∀ y ∈ H, (θ ^ k) y ∈ H := by
    induction k with
    | zero => exact fun y hy => hy
    | succ k ih =>
      intro y hy
      rw [pow_succ', MulAut.mul_apply]
      exact h _ (ih y hy)
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have hx' : (θ ^ j) (θ x) ∈ H := hp j _ hx
  rwa [← MulAut.mul_apply, ← pow_succ, hθ, MulAut.one_apply] at hx'

variable [TopologicalSpace G] (B : BorelData G)

/-- A finite-order automorphism preserving the torus, the radical and the level
gives a cyclic action on the Borel data, with the Weyl automorphism induced on
the normalizer. -/
def CyclicBorelAction.ofMulAut (θ : MulAut G) (d : ℕ) (hd : 0 < d) (hθ : θ ^ d = 1)
    (hM : ∀ t, θ t ∈ B.borel.M ↔ t ∈ B.borel.M)
    (hU : ∀ x, θ x ∈ B.borel.U ↔ x ∈ B.borel.U)
    (hK : ∀ k, θ k ∈ B.level.subgroup ↔ k ∈ B.level.subgroup) : CyclicBorelAction B where
  automorphism := θ
  degree := d
  degree_pos := hd
  period := hθ
  preserves_torus := hM
  preserves_radical := hU
  preserves_level := hK
  weyl := weylMulAut θ B.borel.M hM
  weyl_action := weylMulAut_torusAction θ B.borel.M hM

@[simp]
theorem CyclicBorelAction.ofMulAut_automorphism (θ : MulAut G) (d : ℕ) (hd : 0 < d)
    (hθ : θ ^ d = 1) (hM : ∀ t, θ t ∈ B.borel.M ↔ t ∈ B.borel.M)
    (hU : ∀ x, θ x ∈ B.borel.U ↔ x ∈ B.borel.U)
    (hK : ∀ k, θ k ∈ B.level.subgroup ↔ k ∈ B.level.subgroup) :
    (CyclicBorelAction.ofMulAut B θ d hd hθ hM hU hK).automorphism = θ :=
  rfl

/-- The restriction of a finite-order automorphism to a closed subgroup containing the
torus gives a cyclic action on the restricted Borel data. -/
def CyclicBorelAction.ofRestrict (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hMH : B.borel.M ≤ H) (θ : MulAut G) (d : ℕ) (hd : 0 < d) (hθ : θ ^ d = 1)
    (hθH : ∀ x, θ x ∈ H ↔ x ∈ H)
    (hM : ∀ t, θ t ∈ B.borel.M ↔ t ∈ B.borel.M)
    (hU : ∀ x, θ x ∈ B.borel.U ↔ x ∈ B.borel.U)
    (hK : ∀ k, θ k ∈ B.level.subgroup ↔ k ∈ B.level.subgroup) :
    CyclicBorelAction (B.restrict H hH hMH) :=
  CyclicBorelAction.ofMulAut _ (restrictMulAut θ H hθH) d hd (restrictMulAut_pow_eq_one hθ)
    (fun t => hM t) (fun x => hU x) (fun k => hK k)

@[simp]
theorem CyclicBorelAction.ofRestrict_automorphism_apply (H : Subgroup G)
    (hH : IsClosed (H : Set G)) (hMH : B.borel.M ≤ H) (θ : MulAut G) (d : ℕ) (hd : 0 < d)
    (hθ : θ ^ d = 1) (hθH : ∀ x, θ x ∈ H ↔ x ∈ H)
    (hM : ∀ t, θ t ∈ B.borel.M ↔ t ∈ B.borel.M)
    (hU : ∀ x, θ x ∈ B.borel.U ↔ x ∈ B.borel.U)
    (hK : ∀ k, θ k ∈ B.level.subgroup ↔ k ∈ B.level.subgroup) (x : H) :
    ((CyclicBorelAction.ofRestrict B H hH hMH θ d hd hθ hθH hM hU hK).automorphism x : G) =
      θ x :=
  rfl

end PrincipalSeries

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The generator acts on the matrix coordinates entrywise by the coefficient action. -/
theorem linearMatrix_action (g : D.upper.G) (i j : Fin n) :
    D.upper.linearMatrix (D.action g) i j = D.coefficientAction (D.upper.linearMatrix g i j) :=
  rfl

/-- The generator preserves the diagonal torus. -/
theorem action_mem_T_iff (g : D.upper.G) : D.action g ∈ D.upper.T ↔ g ∈ D.upper.T := by
  rw [SimilitudeModel.mem_T_iff, SimilitudeModel.mem_T_iff]
  constructor
  · intro h i j hij
    have := h hij
    change D.upper.linearMatrix (D.action g) i j = 0 at this
    rw [D.linearMatrix_action] at this
    exact (map_eq_zero_iff _ D.coefficientAction.injective).mp this
  · intro h i j hij
    change D.upper.linearMatrix (D.action g) i j = 0
    rw [D.linearMatrix_action]
    rw [show D.upper.linearMatrix g i j = 0 from h hij, map_zero]

/-- The generator preserves the upper unitriangular radical. -/
theorem action_mem_N_iff (g : D.upper.G) : D.action g ∈ D.upper.N ↔ g ∈ D.upper.N := by
  change D.upper.linearMatrix (D.action g) ∈ GeneralLinear.upperUnipotent n D.upper.M ↔
    D.upper.linearMatrix g ∈ GeneralLinear.upperUnipotent n D.upper.M
  simp only [GeneralLinear.mem_upperUnipotent_iff, D.linearMatrix_action,
    map_eq_zero_iff _ D.coefficientAction.injective]
  refine and_congr Iff.rfl (forall_congr' fun i => ?_)
  exact map_eq_one_iff _ D.coefficientAction.injective

/-- The base scalars in the upper coefficient algebra. -/
def baseScalar : F →+* D.upper.M := D.coefficientExtend.comp D.base.scalar

omit [NeZero n] in
theorem continuous_baseScalar : Continuous D.baseScalar :=
  D.coefficientExtend_closed.continuous.comp D.base.scalar_closedEmbedding.continuous

omit [NeZero n] in
@[simp]
theorem coefficientAction_baseScalar (a : F) :
    D.coefficientAction (D.baseScalar a) = D.baseScalar a :=
  D.coefficientAction_extend _

omit [NeZero n] in
/-- A ring automorphism of the upper coefficient algebra fixing the base scalars is
continuous: it is linear over `ℚ_p` acting through `F`, and the coefficient algebra is a
finite-dimensional Hausdorff vector space over `ℚ_p`. -/
theorem continuous_of_baseScalar (e : D.upper.M ≃+* D.upper.M)
    (he : ∀ a, e (D.baseScalar a) = D.baseScalar a) : Continuous e := by
  let p := CharZeroLocalField.residueChar F
  let ι : ℚ_[p] →+* D.upper.M := D.baseScalar.comp (CharZeroLocalField.padicEmbedding F)
  let : Algebra ℚ_[p] D.upper.M := ι.toAlgebra
  have : ContinuousSMul ℚ_[p] D.upper.M := continuousSMul_of_algebraMap _ _
    (D.continuous_baseScalar.comp (CharZeroLocalField.continuous_padicEmbedding F))
  have : FiniteDimensional ℚ_[p] D.upper.M := FiniteDimensional.of_locallyCompactSpace ℚ_[p]
  let f : D.upper.M →ₗ[ℚ_[p]] D.upper.M :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun c x => by
        simp only [Algebra.smul_def, map_mul, RingHom.id_apply]
        congr 1
        exact he _ }
  exact f.continuous_of_finiteDimensional

omit [NeZero n] in
theorem continuous_coefficientAction_symm : Continuous D.coefficientAction.symm :=
  D.continuous_of_baseScalar _ fun a =>
    D.coefficientAction.symm_apply_eq.mpr (D.coefficientAction_baseScalar a).symm

end UnramifiedSimilitudeDatum

section IntegralProduct

open Filter _root_.Topology ValuativeRel

variable {W : Type*} {B : W → Type*} [∀ w, Field (B w)] [∀ w, ValuativeRel (B w)]
  [∀ w, TopologicalSpace (B w)] [∀ w, IsNonarchimedeanLocalField (B w)]

/-- In a product of local fields, the powers of an element tend to zero exactly
when every component has valuation less than one. -/
theorem tendsto_pow_zero_pi_iff (y : ∀ w, B w) :
    Tendsto (fun k : ℕ => y ^ k) atTop (𝓝 0) ↔ ∀ w, valuation (B w) (y w) < 1 := by
  rw [tendsto_pi_nhds]
  refine forall_congr' fun w => ?_
  rw [LocalField.valuation_lt_one_iff_tendsto_pow]
  simp only [Pi.pow_apply, Pi.zero_apply]

/-- The integral elements of a product of local fields are those whose products
with topologically nilpotent elements are topologically nilpotent. -/
theorem forall_valuation_le_one_iff (x : ∀ w, B w) :
    (∀ w, valuation (B w) (x w) ≤ 1) ↔
      ∀ y : (∀ w, B w), Tendsto (fun k : ℕ => y ^ k) atTop (𝓝 0) →
        Tendsto (fun k : ℕ => (x * y) ^ k) atTop (𝓝 0) := by
  classical
  simp only [tendsto_pow_zero_pi_iff, Pi.mul_apply]
  constructor
  · intro hx y hy w
    exact (LocalField.valuation_le_one_iff_forall (x w)).mp (hx w) (y w) (hy w)
  · intro h w
    rw [LocalField.valuation_le_one_iff_forall]
    intro z hz
    have := h (Pi.single w z) (fun v => by
      by_cases hv : v = w
      · subst hv
        simpa using hz
      · simp [hv])
    simpa using this w

omit [∀ w, ValuativeRel (B w)] [∀ w, IsNonarchimedeanLocalField (B w)] in
private theorem tendsto_pow_map {e : (∀ w, B w) ≃+* (∀ w, B w)} (he : Continuous e)
    {y : ∀ w, B w} (hy : Tendsto (fun k : ℕ => y ^ k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => e y ^ k) atTop (𝓝 0) := by
  have := (he.tendsto 0).comp hy
  rw [map_zero] at this
  simpa [Function.comp_def, map_pow] using this

private theorem forall_valuation_le_one_map {e : (∀ w, B w) ≃+* (∀ w, B w)}
    (he : Continuous e) (he' : Continuous e.symm) {x : ∀ w, B w}
    (hx : ∀ w, valuation (B w) (x w) ≤ 1) : ∀ w, valuation (B w) (e x w) ≤ 1 := by
  rw [forall_valuation_le_one_iff] at hx ⊢
  intro y hy
  have h := tendsto_pow_map he (hx _ (tendsto_pow_map (e := e.symm) he' hy))
  simpa using h

/-- A ring automorphism of a finite product of local fields which is a homeomorphism
preserves the product of the valuation rings. -/
theorem forall_valuation_le_one_map_iff (e : (∀ w, B w) ≃+* (∀ w, B w)) (he : Continuous e)
    (he' : Continuous e.symm) (x : ∀ w, B w) :
    (∀ w, valuation (B w) (e x w) ≤ 1) ↔ ∀ w, valuation (B w) (x w) ≤ 1 := by
  refine ⟨fun h => ?_, forall_valuation_le_one_map he he'⟩
  have := forall_valuation_le_one_map (e := e.symm) he' (by simpa using he) h
  simpa using this

end IntegralProduct

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

open ValuativeRel

omit [NeZero n] in
theorem ambientAction_val_mem_order_iff (y : D.upper.H) :
    (D.ambientAction y).val ∈ D.upper.unitary.order ↔ y.val ∈ D.upper.unitary.order := by
  have key (i j : Fin n) :
      (∀ w, valuation (D.upper.unitary.B w) ((D.ambientAction y).val w i j) ≤ 1) ↔
        ∀ w, valuation (D.upper.unitary.B w) (y.val w i j) ≤ 1 := by
    have h := forall_valuation_le_one_map_iff D.coefficientAction D.continuous_coefficientAction
      D.continuous_coefficientAction_symm (fun w => y.val w i j)
    exact h
  change (∀ w i j, valuation (D.upper.unitary.B w) ((D.ambientAction y).val w i j) ≤ 1) ↔
    ∀ w i j, valuation (D.upper.unitary.B w) (y.val w i j) ≤ 1
  constructor
  · intro h w i j
    exact (key i j).mp (fun w => h w i j) w
  · intro h w i j
    exact (key i j).mpr (fun w => h w i j) w

/-- The generator preserves the hyperspecial level. -/
theorem action_mem_hyperspecial_iff (g : D.upper.G) :
    D.action g ∈ D.upper.K.subgroup ↔ g ∈ D.upper.K.subgroup := by
  change D.ambientAction (D.upper.matrixUnit g) ∈ D.upper.unitary.KH.subgroup ↔
    D.upper.matrixUnit g ∈ D.upper.unitary.KH.subgroup
  change D.ambientAction (D.upper.matrixUnit g) ∈ D.upper.unitary.order.toSubmonoid.units ↔
    D.upper.matrixUnit g ∈ D.upper.unitary.order.toSubmonoid.units
  rw [Submonoid.mem_units_iff, Submonoid.mem_units_iff, ← map_inv]
  exact and_congr (D.ambientAction_val_mem_order_iff _) (D.ambientAction_val_mem_order_iff _)

end UnramifiedSimilitudeDatum

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

omit [NeZero n] in
/-- The generator only mixes coefficient components above the same base component. -/
theorem coefficientAction_apply_eq_zero {x : D.upper.M} {w : D.upper.unitary.W}
    (hx : ∀ v, D.componentSource v = D.componentSource w → x v = 0) :
    D.coefficientAction x w = 0 := by
  classical
  let e : D.base.M := fun u => if u = D.componentSource w then 1 else 0
  set E : D.upper.M := D.coefficientExtend e with hEdef
  have hfix : D.coefficientAction E = E := by
    rw [hEdef]
    exact D.coefficientAction_extend _
  have hE (v : D.upper.unitary.W) :
      E v = if D.componentSource v = D.componentSource w then 1 else 0 := by
    rw [hEdef, D.coefficientExtend_apply]
    change D.componentExtend v (if D.componentSource v = D.componentSource w then 1 else 0) = _
    split_ifs <;> simp
  have hxE : x * E = 0 := by
    funext v
    rw [Pi.mul_apply, Pi.zero_apply, hE]
    split_ifs with h
    · rw [hx v h, zero_mul]
    · rw [mul_zero]
  have h := congrFun (congrArg D.coefficientAction hxE) w
  rw [map_mul, hfix, map_zero, Pi.mul_apply, Pi.zero_apply, hE] at h
  simpa using h

/-- The generator preserves each scalar-extended standard Levi. -/
theorem action_mem_extendStandardLevi_iff (P : StandardLeviShape D.base.unitary)
    (g : D.upper.G) :
    D.action g ∈ D.upper.standardLevi (D.extendStandardLeviShape P) ↔
      g ∈ D.upper.standardLevi (D.extendStandardLeviShape P) := by
  refine PrincipalSeries.mem_iff_of_mapsTo_of_pow_eq_one D.cyclic.pos D.action_period
    (fun x hx => ?_) g
  rw [SimilitudeModel.mem_standardLevi_iff_offBlock_eq_zero] at hx ⊢
  intro w i j hij
  change D.coefficientAction (fun v => (D.upper.matrixUnit x).val v i j) w = 0
  apply D.coefficientAction_apply_eq_zero
  intro v hv
  apply hx v i j
  change (P.blocks (D.componentSource v)).coordinateBlock i ≠
    (P.blocks (D.componentSource v)).coordinateBlock j
  rw [hv]
  exact hij

/-- The generator as a cyclic action on the upper principal-series Borel data. -/
def cyclicBorelAction : PrincipalSeries.CyclicBorelAction D.upper.principalSeriesBorel :=
  PrincipalSeries.CyclicBorelAction.ofMulAut _ D.action D.degree D.cyclic.pos D.action_period
    D.action_mem_T_iff D.action_mem_N_iff D.action_mem_hyperspecial_iff

@[simp] theorem cyclicBorelAction_automorphism : D.cyclicBorelAction.automorphism = D.action :=
  rfl

@[simp] theorem cyclicBorelAction_degree : D.cyclicBorelAction.degree = D.degree :=
  rfl

/-- The generator as a cyclic action on the Borel data of a scalar-extended standard Levi. -/
def leviCyclicBorelAction (P : StandardLeviShape D.base.unitary) :
    PrincipalSeries.CyclicBorelAction
      (D.upper.standardLeviPrincipalSeriesBorel (D.extendStandardLeviShape P)) :=
  PrincipalSeries.CyclicBorelAction.ofRestrict _ _ _ _ D.action D.degree D.cyclic.pos
    D.action_period (D.action_mem_extendStandardLevi_iff P) D.action_mem_T_iff
    D.action_mem_N_iff D.action_mem_hyperspecial_iff

theorem leviCyclicBorelAction_automorphism (P : StandardLeviShape D.base.unitary) :
    (D.upper.standardLevi (D.extendStandardLeviShape P)).subtype.comp
        (D.leviCyclicBorelAction P).automorphism.toMonoidHom =
      D.action.toMonoidHom.comp (D.upper.standardLevi (D.extendStandardLeviShape P)).subtype :=
  rfl

@[simp] theorem leviCyclicBorelAction_degree (P : StandardLeviShape D.base.unitary) :
    (D.leviCyclicBorelAction P).degree = D.degree :=
  rfl

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
