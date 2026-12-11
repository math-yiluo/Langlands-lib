import Langlands.BaseChange.Unitary.SimilitudeComponentSource
import Langlands.BaseChange.Unitary.SimilitudeCyclicBorelAction
import Langlands.BaseChange.Unitary.SimilitudeWeylPermutation
import Langlands.BaseChange.Unitary.SimilitudeSplitLevel

/-! # The torus norm and the fixed Weyl group for unramified similitude groups

See `SimilitudeNormComparison.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Group.RelativeWeyl Langlands.GeneralLinear Langlands.GeneralLinear.BruhatNormalForm
  Langlands.Shimura

universe u v

namespace Langlands.BaseChange.Unitary

/-- The centralizer is normal in the normalizer; stated for the relative Weyl denominator so
that instance search finds it directly for concrete tori. -/
local instance (priority := high) denominator_normal {G : Type*} [Group G] (T : Subgroup G) :
    (denominator T).Normal :=
  Subgroup.normal_subgroupOf_centralizer_normalizer _

section WeylMap

variable {H : Type u} [Group H] {G : Type v} [Group G]

/-- A homomorphism carrying normalizers into normalizers and centralizers into centralizers
induces a homomorphism of relative Weyl quotients. -/
def weylMap (f : H →* G) (T₀ : Subgroup H) (T : Subgroup G)
    (hN : ∀ x ∈ normalizer T₀, f x ∈ normalizer T)
    (hZ : ∀ x ∈ centralizer T₀, f x ∈ centralizer T) : Weyl T₀ →* Weyl T :=
  QuotientGroup.map (denominator T₀) (denominator T)
    ((f.comp (normalizer T₀).subtype).codRestrict (normalizer T) fun x => hN x x.2)
    (fun x hx => hZ x hx)

@[simp]
theorem weylMap_mk (f : H →* G) (T₀ : Subgroup H) (T : Subgroup G)
    (hN : ∀ x ∈ normalizer T₀, f x ∈ normalizer T)
    (hZ : ∀ x ∈ centralizer T₀, f x ∈ centralizer T) (x : normalizer T₀) :
    weylMap f T₀ T hN hZ (QuotientGroup.mk x) = QuotientGroup.mk ⟨f x, hN x x.2⟩ :=
  rfl

/-- The induced map is injective when a normalizer element whose image centralizes `T`
centralizes `T₀`. -/
theorem weylMap_injective (f : H →* G) (T₀ : Subgroup H) (T : Subgroup G)
    (hN : ∀ x ∈ normalizer T₀, f x ∈ normalizer T)
    (hZ : ∀ x ∈ centralizer T₀, f x ∈ centralizer T)
    (hZ' : ∀ x ∈ normalizer T₀, f x ∈ centralizer T → x ∈ centralizer T₀) :
    Function.Injective (weylMap f T₀ T hN hZ) := by
  refine (injective_iff_map_eq_one' _).mpr fun w => ?_
  induction w using QuotientGroup.induction_on with
  | H x =>
    rw [weylMap_mk, QuotientGroup.eq_one_iff, QuotientGroup.eq_one_iff]
    exact ⟨fun h => hZ' x x.2 h, fun h => hZ x h⟩

/-- Normalizer elements of the torus inside a subgroup containing it normalize the torus. -/
theorem subtype_mem_normalizer {T K : Subgroup G} (hTK : T ≤ K) {x : K}
    (hx : x ∈ normalizer (T.comap K.subtype)) : (x : G) ∈ normalizer T := by
  refine Subgroup.mem_normalizer_iff.mpr fun t => ⟨fun ht => ?_, fun ht => ?_⟩
  · exact (Subgroup.mem_normalizer_iff.mp hx ⟨t, hTK ht⟩).mp ht
  · have htK : t ∈ K := by
      have h := K.mul_mem (K.mul_mem (K.inv_mem x.2) (hTK ht)) x.2
      rwa [show (x : G)⁻¹ * (x * t * (x : G)⁻¹) * x = t by group] at h
    exact (Subgroup.mem_normalizer_iff.mp hx ⟨t, htK⟩).mpr ht

/-- An element of a subgroup normalizing the torus normalizes it inside the subgroup. -/
theorem mem_normalizer_comap_subtype {T K : Subgroup G} {x : K}
    (hx : (x : G) ∈ normalizer T) : x ∈ normalizer (T.comap K.subtype) :=
  Subgroup.mem_normalizer_iff.mpr fun t => Subgroup.mem_normalizer_iff.mp hx t

theorem subtype_mem_centralizer {T K : Subgroup G} (hTK : T ≤ K) {x : K}
    (hx : x ∈ centralizer (T.comap K.subtype)) : (x : G) ∈ centralizer T :=
  Subgroup.mem_centralizer_iff.mpr fun t ht =>
    congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hx ⟨t, hTK ht⟩ ht)

theorem mem_centralizer_comap_subtype {T K : Subgroup G} {x : K}
    (hx : (x : G) ∈ centralizer T) : x ∈ centralizer (T.comap K.subtype) :=
  Subgroup.mem_centralizer_iff.mpr fun t ht =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp hx t ht)

/-- The relative Weyl quotient of the torus in a subgroup containing it maps to that in the
ambient group. -/
def weylInclusion (T K : Subgroup G) (hTK : T ≤ K) :
    Weyl (T.comap K.subtype) →* Weyl T :=
  weylMap K.subtype _ T (fun _ hx => subtype_mem_normalizer hTK hx)
    (fun _ hx => subtype_mem_centralizer hTK hx)

theorem weylInclusion_injective (T K : Subgroup G) (hTK : T ≤ K) :
    Function.Injective (weylInclusion T K hTK) :=
  weylMap_injective _ _ _ _ _ fun _ _ hx => mem_centralizer_comap_subtype hx

end WeylMap

namespace PrincipalSeries.CyclicBorelAction

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G} (σ : CyclicBorelAction B)
  {H : Type v} [Group H] [TopologicalSpace H] {B₀ : BorelData H}

/-- An injective homomorphism of Weyl groups with image the fixed Weyl elements identifies
its source with the fixed Weyl group. -/
def fixedEquivOfHom (f : B₀.W →* B.W) (hf : Function.Injective f)
    (hmem : ∀ w, f w ∈ σ.fixedWeyl) (hsurj : ∀ x ∈ σ.fixedWeyl, ∃ w, f w = x) :
    B₀.W ≃* σ.fixedWeyl :=
  MulEquiv.ofBijective (f.codRestrict _ hmem)
    ⟨fun _ _ h => hf (congrArg Subtype.val h), fun x => by
      obtain ⟨w, hw⟩ := hsurj x.1 x.2
      exact ⟨w, Subtype.ext hw⟩⟩

@[simp]
theorem fixedEquivOfHom_apply (f : B₀.W →* B.W) (hf : Function.Injective f)
    (hmem : ∀ w, f w ∈ σ.fixedWeyl) (hsurj : ∀ x ∈ σ.fixedWeyl, ∃ w, f w = x) (w : B₀.W) :
    (σ.fixedEquivOfHom f hf hmem hsurj w : B.W) = f w :=
  rfl


section Restrict

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {G₀ : Type v} [Group G₀] [TopologicalSpace G₀] {B₀ : BorelData G₀}

/-- The inclusion of Weyl quotients intertwines the restricted automorphism with the
automorphism. -/
theorem weylInclusion_weylMulAut (θ : MulAut G) (H : Subgroup G) (hMH : B.borel.M ≤ H)
    (hθH : ∀ x, θ x ∈ H ↔ x ∈ H) (hM : ∀ t, θ t ∈ B.borel.M ↔ t ∈ B.borel.M)
    (x : Weyl (B.borel.M.comap H.subtype)) :
    weylInclusion B.borel.M H hMH (weylMulAut (restrictMulAut θ H hθH)
        (B.borel.M.comap H.subtype) (fun t => hM t) x) =
      weylMulAut θ B.borel.M hM (weylInclusion B.borel.M H hMH x) := by
  induction x using QuotientGroup.induction_on with
  | H m => rfl

/-- If the torus is its own centralizer, the chosen representative of the image of a Weyl
element of a subgroup containing the torus lies in that subgroup. -/
theorem out_weylInclusion_mem (H : Subgroup G) (hMH : B.borel.M ≤ H)
    (hZ : ∀ c ∈ centralizer B.borel.M, c ∈ B.borel.M) (x : Weyl (B.borel.M.comap H.subtype)) :
    (Quotient.out (weylInclusion B.borel.M H hMH x) : normalizer B.borel.M).1 ∈ H := by
  induction x using QuotientGroup.induction_on with
  | H m =>
    have he : (QuotientGroup.mk (Quotient.out (weylInclusion B.borel.M H hMH
        (QuotientGroup.mk m))) : Weyl B.borel.M) =
        QuotientGroup.mk ⟨(m : H).1, subtype_mem_normalizer hMH m.2⟩ :=
      QuotientGroup.out_eq' _
    have h4 := QuotientGroup.eq.mp he
    have hc : ((Quotient.out (weylInclusion B.borel.M H hMH (QuotientGroup.mk m)) :
        normalizer B.borel.M) : G)⁻¹ * (m : H).1 ∈ B.borel.M :=
      hZ _ h4
    have h := H.mul_mem (m : H).2 (H.inv_mem (hMH hc))
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h

variable (θ : MulAut G) (d : ℕ) (hd : 0 < d) (hθ : θ ^ d = 1)
  (hM : ∀ t, θ t ∈ B.borel.M ↔ t ∈ B.borel.M) (hU : ∀ x, θ x ∈ B.borel.U ↔ x ∈ B.borel.U)
  (hK : ∀ k, θ k ∈ B.level.subgroup ↔ k ∈ B.level.subgroup)
  (H : Subgroup G) (hH : IsClosed (H : Set G)) (hMH : B.borel.M ≤ H)
  (hθH : ∀ x, θ x ∈ H ↔ x ∈ H)
  (H₀ : Subgroup G₀) (hH₀ : IsClosed (H₀ : Set G₀)) (hMH₀ : B₀.borel.M ≤ H₀) (f : G₀ →* G)

/-- Restrict a norm comparison to closed subgroups containing the tori. The Weyl
identification is induced by a homomorphism `f` of the base group which is fixed by the
generator, carries the base subgroup exactly into the subgroup, and realizes the given
identification on normalizer representatives; its surjectivity on the subgroups is the
hypothesis `hsurj`. -/
def NormComparison.restrict
    (N : (ofMulAut B θ d hd hθ hM hU hK).NormComparison B₀)
    (hfH : ∀ g, f g ∈ H ↔ g ∈ H₀)
    (hfN : ∀ x ∈ normalizer B₀.borel.M, f x ∈ normalizer B.borel.M)
    (hfM : ∀ t ∈ B₀.borel.M, f t ∈ B.borel.M)
    (hfM' : ∀ t, f t ∈ B.borel.M → t ∈ B₀.borel.M)
    (hθf : ∀ g, θ (f g) = f g)
    (hZ : ∀ c ∈ centralizer B.borel.M, c ∈ B.borel.M)
    (hZ₀ : ∀ c ∈ centralizer B₀.borel.M, c ∈ B₀.borel.M)
    (hMc : B.borel.M ≤ centralizer B.borel.M)
    (hM₀c : B₀.borel.M ≤ centralizer B₀.borel.M)
    (hfix : ∀ x : normalizer B₀.borel.M, (N.fixedEquiv (QuotientGroup.mk x) : B.W) =
      QuotientGroup.mk ⟨f x, hfN x x.2⟩)
    (hsurj : ∀ x : B.W, x ∈ (ofMulAut B θ d hd hθ hM hU hK).fixedWeyl →
      (Quotient.out x : normalizer B.borel.M).1 ∈ H →
        ∃ (n₀ : G₀) (hn₀ : n₀ ∈ normalizer B₀.borel.M), n₀ ∈ H₀ ∧
          (QuotientGroup.mk ⟨f n₀, hfN n₀ hn₀⟩ : B.W) = x) :
    (ofRestrict B H hH hMH θ d hd hθ hθH hM hU hK).NormComparison
      (B₀.restrict H₀ hH₀ hMH₀) :=
  let fH : H₀ →* H := (f.comp H₀.subtype).codRestrict H fun g => (hfH g).mpr g.2
  let hNH : ∀ x ∈ normalizer (B₀.borel.M.comap H₀.subtype),
      fH x ∈ normalizer (B.borel.M.comap H.subtype) := fun x hx =>
    mem_normalizer_comap_subtype (hfN _ (subtype_mem_normalizer hMH₀ hx))
  let hZH : ∀ x ∈ centralizer (B₀.borel.M.comap H₀.subtype),
      fH x ∈ centralizer (B.borel.M.comap H.subtype) := fun x hx =>
    mem_centralizer_comap_subtype (hMc (hfM _ (hZ₀ _ (subtype_mem_centralizer hMH₀ hx))))
  let wH := weylMap fH _ _ hNH hZH
  { norm :=
      { toFun := fun t => ⟨⟨(N.norm ⟨t.1.1, t.2⟩).1, hMH₀ (N.norm ⟨t.1.1, t.2⟩).2⟩,
          (N.norm ⟨t.1.1, t.2⟩).2⟩
        map_one' := by
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun x : B₀.borel.M => (x : G₀)) (map_one N.norm)
        map_mul' := fun s t => by
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun x : B₀.borel.M => (x : G₀))
            (map_mul N.norm ⟨s.1.1, s.2⟩ ⟨t.1.1, t.2⟩) }
    maps_level := fun t ht => N.maps_level (show (⟨t.1.1, t.2⟩ : B.borel.M) ∈
      B.torusLevel.subgroup from ht)
    norm_invariant := by
      refine MonoidHom.ext fun t => ?_
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun x : B₀.borel.M => (x : G₀))
        (DFunLike.congr_fun N.norm_invariant ⟨t.1.1, t.2⟩)
    fixedEquiv := (ofRestrict B H hH hMH θ d hd hθ hθH hM hU hK).fixedEquivOfHom wH
      (weylMap_injective _ _ _ _ _ fun _ _ hx => mem_centralizer_comap_subtype
        (hM₀c (hfM' _ (hZ _ (subtype_mem_centralizer hMH hx)))))
      (fun w => by
        induction w using QuotientGroup.induction_on with
        | H x => exact congrArg QuotientGroup.mk (Subtype.ext (Subtype.ext (hθf _))))
      (fun x hx => by
        have hx' : weylInclusion B.borel.M H hMH x ∈ (ofMulAut B θ d hd hθ hM hU hK).fixedWeyl :=
          (weylInclusion_weylMulAut θ H hMH hθH hM x).symm.trans
            (congrArg (weylInclusion B.borel.M H hMH) hx)
        obtain ⟨n₀, hn₀, hn₀H, he⟩ := hsurj _ hx' (out_weylInclusion_mem H hMH hZ x)
        exact ⟨QuotientGroup.mk ⟨⟨n₀, hn₀H⟩, mem_normalizer_comap_subtype hn₀⟩,
          weylInclusion_injective B.borel.M H hMH he⟩)
    equivariant := fun w t => by
      induction w using QuotientGroup.induction_on with
      | H x =>
        have h := N.equivariant (QuotientGroup.mk ⟨x.1.1, subtype_mem_normalizer hMH₀ x.2⟩)
          ⟨t.1.1, t.2⟩
        rw [hfix] at h
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun x : B₀.borel.M => (x : G₀)) h }

end Restrict

end PrincipalSeries.CyclicBorelAction

section Integrality

open ValuativeRel

/-- In a nonarchimedean local field, the integers are the elements with relatively
compact powers. -/
theorem valuation_le_one_iff_hasCompactPowers {K : Type*} [Field K] [TopologicalSpace K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] (x : K) :
    valuation K x ≤ 1 ↔ HasCompactPowers x :=
  (HasCompactPowers.iff_mem_integers (LocalFieldData.ofInstances K) x).symm

end Integrality

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

open ValuativeRel

section Level

omit [NeZero n] in
/-- Scalar extension preserves and reflects integrality of coefficients. -/
theorem coefficientExtend_integral_iff (x : D.base.M) :
    (∀ w, valuation (D.upper.unitary.B w) (D.coefficientExtend x w) ≤ 1) ↔
      ∀ v, valuation (D.base.unitary.B v) (x v) ≤ 1 := by
  simp only [valuation_le_one_iff_hasCompactPowers]
  have h₁ := HasCompactPowers.pi_iff (D.coefficientExtend x)
  have h₂ := HasCompactPowers.pi_iff x
  rw [← h₁, ← h₂]
  constructor
  · rintro ⟨K, hK, hx⟩
    refine ⟨D.coefficientExtend ⁻¹' K, D.coefficientExtend_closed.isCompact_preimage hK,
      fun k => ?_⟩
    simpa only [Set.mem_preimage, map_pow] using hx k
  · intro hx
    exact hx.map D.coefficientExtend.toMonoidHom D.coefficientExtend_closed.continuous

omit [NeZero n] in
theorem ambientExtend_val_mem_order_iff (y : D.base.H) :
    (D.ambientExtend y).val ∈ D.upper.unitary.order ↔ y.val ∈ D.base.unitary.order := by
  have key (i j : Fin n) := D.coefficientExtend_integral_iff (fun v => y.val v i j)
  change (∀ w i j, valuation (D.upper.unitary.B w) ((D.ambientExtend y).val w i j) ≤ 1) ↔
    ∀ v i j, valuation (D.base.unitary.B v) (y.val v i j) ≤ 1
  constructor
  · intro h v i j
    exact (key i j).mp (fun w => h w i j) v
  · intro h w i j
    exact (key i j).mpr (fun v => h v i j) w

/-- Scalar extension preserves and reflects membership in the hyperspecial subgroups. -/
theorem baseChange_mem_hyperspecial_iff (g : D.base.G) :
    D.baseChange g ∈ D.upper.K.subgroup ↔ g ∈ D.base.K.subgroup := by
  change D.ambientExtend (D.base.matrixUnit g) ∈ D.upper.unitary.KH.subgroup ↔
    D.base.matrixUnit g ∈ D.base.unitary.KH.subgroup
  change D.ambientExtend (D.base.matrixUnit g) ∈ D.upper.unitary.order.toSubmonoid.units ↔
    D.base.matrixUnit g ∈ D.base.unitary.order.toSubmonoid.units
  rw [Submonoid.mem_units_iff, Submonoid.mem_units_iff, ← map_inv]
  exact and_congr (D.ambientExtend_val_mem_order_iff _) (D.ambientExtend_val_mem_order_iff _)

theorem pow_action_mem_hyperspecial (g : D.upper.G) (hg : g ∈ D.upper.K.subgroup) (d : ℕ) :
    (D.action ^ d) g ∈ D.upper.K.subgroup := by
  induction d with
  | zero => simpa only [pow_zero, MulAut.one_apply] using hg
  | succ d ih =>
    rw [pow_succ', MulAut.mul_apply]
    exact (D.action_mem_hyperspecial_iff _).mpr ih

theorem orderedNorm_mem_hyperspecial (g : D.upper.G) (hg : g ∈ D.upper.K.subgroup) (d : ℕ) :
    orderedNorm D.action d g ∈ D.upper.K.subgroup := by
  induction d with
  | zero => exact D.upper.K.subgroup.one_mem
  | succ d ih =>
    rw [orderedNorm_succ]
    exact D.upper.K.subgroup.mul_mem ih (D.pow_action_mem_hyperspecial g hg d)

/-- The torus norm carries the hyperspecial part of the upper torus into that of the
base torus. -/
theorem torusNorm_mem_hyperspecial (t : D.upper.T) (ht : t.val ∈ D.upper.K.subgroup) :
    (D.torusNorm t).val ∈ D.base.K.subgroup := by
  apply (D.baseChange_mem_hyperspecial_iff _).mp
  rw [D.baseChange_torusNorm]
  exact D.orderedNorm_mem_hyperspecial t.val ht D.degree

end Level

section Norm

theorem baseChange_injective : Function.Injective D.baseChange :=
  D.isClosedEmbedding_baseChange.injective

/-- The torus norm is invariant under the generator. -/
theorem torusNorm_torusAutomorphism (t : D.upper.principalSeriesBorel.borel.M) :
    D.torusNorm (D.cyclicBorelAction.torusAutomorphism t) = D.torusNorm t := by
  apply Subtype.ext
  apply D.baseChange_injective
  have e₁ := D.baseChange_torusNorm (D.cyclicBorelAction.torusAutomorphism t)
  have e₂ := D.baseChange_torusNorm t
  have h := orderedNorm_hom D.action.toMonoidHom D.action D.action (fun _ => rfl) D.degree t.val
  have h' : D.norm (D.action t.val) = D.norm t.val := by
    calc orderedNorm D.action D.degree (D.action t.val) = D.action (D.norm t.val) := h.symm
      _ = D.norm t.val := by rw [← e₂, D.action_baseChange]
  exact e₁.trans (h'.trans e₂.symm)

/-- The torus norm intertwines conjugation by a base element with conjugation by its
scalar extension. -/
theorem torusNorm_conj_val (x : D.base.G) (t : D.upper.T)
    (h : D.baseChange x * t.val * (D.baseChange x)⁻¹ ∈ D.upper.T) :
    (D.torusNorm ⟨_, h⟩).val = x * (D.torusNorm t).val * x⁻¹ := by
  apply D.baseChange_injective
  rw [D.baseChange_torusNorm, map_mul, map_mul, map_inv, D.baseChange_torusNorm]
  have hx : D.action (D.baseChange x)⁻¹ = (D.baseChange x)⁻¹ := by
    rw [map_inv, D.action_baseChange]
  have key := orderedNorm_twistedConj D.action D.degree (D.baseChange x)⁻¹ t.val
  rw [hx, inv_inv, D.action_period, MulAut.one_apply] at key
  exact key

end Norm

section Weyl

omit [NeZero n] in
private theorem isUnit_two_upper : IsUnit (2 : D.extension.L) := by
  have h := (IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F D.extension.L)
  rwa [map_ofNat] at h

/-- The matrix model of the base Borel data. -/
def baseMatrixModel : D.base.principalSeriesBorel.MatrixModel n D.base.unitary.B :=
  D.base.principalSeriesMatrixModel (IsUnit.mk0 (2 : F) two_ne_zero)

/-- The matrix model of the upper Borel data. -/
def upperMatrixModel : D.upper.principalSeriesBorel.MatrixModel n D.upper.unitary.B :=
  D.upper.principalSeriesMatrixModel (isUnit_two_upper D)

omit [NeZero n] in
theorem toPi_baseChange_apply (g : D.base.G) (w : D.upper.unitary.W) (i j : Fin n) :
    (D.upper.toPi (D.baseChange g) w).val i j =
      D.componentExtend w ((D.base.toPi g (D.componentSource w)).val i j) := by
  change D.coefficientExtend (D.base.linearMatrix g i j) w = _
  rw [D.coefficientExtend_apply]
  rfl

omit [NeZero n] in
theorem isMonomial_toPi_baseChange {g : D.base.G} {w : D.upper.unitary.W}
    (hg : IsMonomial (D.base.toPi g (D.componentSource w))) :
    IsMonomial (D.upper.toPi (D.baseChange g) w) := by
  obtain ⟨τ, hτ⟩ := (isMonomial_iff_support _).mp hg
  refine (isMonomial_iff_support _).mpr ⟨τ, fun i j => ?_⟩
  rw [← hτ i j]
  change (D.upper.toPi (D.baseChange g) w).val i j ≠ 0 ↔
    (D.base.toPi g (D.componentSource w)).val i j ≠ 0
  rw [D.toPi_baseChange_apply, map_ne_zero_iff _ (D.componentExtend w).injective]

omit [NeZero n] in
theorem baseChange_mem_T {g : D.base.G} (hg : g ∈ D.base.T) : D.baseChange g ∈ D.upper.T := by
  rw [SimilitudeModel.mem_T_iff] at hg ⊢
  intro i j hij
  change D.coefficientExtend (D.base.linearMatrix g i j) = 0
  rw [show D.base.linearMatrix g i j = 0 from hg hij, map_zero]

omit [NeZero n] in
theorem mem_T_of_baseChange_mem {g : D.base.G} (hg : D.baseChange g ∈ D.upper.T) :
    g ∈ D.base.T := by
  rw [SimilitudeModel.mem_T_iff] at hg ⊢
  intro i j hij
  have h : D.coefficientExtend (D.base.linearMatrix g i j) = 0 := hg hij
  rw [← map_zero D.coefficientExtend] at h
  exact D.coefficientExtend_closed.injective h

theorem baseChange_mem_normalizer {g : D.base.G}
    (hg : g ∈ normalizer D.base.principalSeriesBorel.borel.M) :
    D.baseChange g ∈ normalizer D.upper.principalSeriesBorel.borel.M := by
  apply D.upperMatrixModel.mem_normalizer_of_isPiMonomial
  intro w
  exact D.isMonomial_toPi_baseChange (D.baseMatrixModel.isPiMonomial_of_mem_normalizer hg _)

theorem mem_normalizer_of_baseChange {g : D.base.G}
    (hg : D.baseChange g ∈ normalizer D.upper.principalSeriesBorel.borel.M) :
    g ∈ normalizer D.base.principalSeriesBorel.borel.M := by
  refine Subgroup.mem_normalizer_iff.mpr fun t => ⟨fun ht => ?_, fun ht => ?_⟩
  · apply D.mem_T_of_baseChange_mem
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.mem_normalizer_iff.mp hg _).mp (D.baseChange_mem_T ht)
  · apply D.mem_T_of_baseChange_mem
    have h := D.baseChange_mem_T ht
    rw [map_mul, map_mul, map_inv] at h
    exact (Subgroup.mem_normalizer_iff.mp hg _).mpr h

/-- Scalar extension on the relative Weyl quotients. -/
def weylBaseChange :=
  weylMap D.baseChange _ _ (fun _ hx => D.baseChange_mem_normalizer hx)
    (fun _ hx => D.upperMatrixModel.M_le_centralizer
      (D.baseChange_mem_T (D.baseMatrixModel.mem_M_of_mem_centralizer hx)))

theorem weylBaseChange_mk (x : normalizer D.base.principalSeriesBorel.borel.M) :
    D.weylBaseChange (QuotientGroup.mk x) =
      QuotientGroup.mk ⟨D.baseChange x, D.baseChange_mem_normalizer x.2⟩ :=
  rfl

theorem weylBaseChange_injective : Function.Injective D.weylBaseChange :=
  weylMap_injective _ _ _ _ _ fun _ _ hx => D.baseMatrixModel.M_le_centralizer
    (D.mem_T_of_baseChange_mem (D.upperMatrixModel.mem_M_of_mem_centralizer hx))

theorem weylBaseChange_mem_fixedWeyl (w : D.base.principalSeriesBorel.W) :
    D.weylBaseChange w ∈ D.cyclicBorelAction.fixedWeyl := by
  induction w using QuotientGroup.induction_on with
  | H x =>
    change (QuotientGroup.mk (PrincipalSeries.normalizerMulAut D.action
        D.upper.principalSeriesBorel.borel.M D.action_mem_T_iff
          ⟨D.baseChange x, D.baseChange_mem_normalizer x.2⟩) : D.upper.principalSeriesBorel.W) =
      QuotientGroup.mk ⟨D.baseChange x, D.baseChange_mem_normalizer x.2⟩
    exact congrArg QuotientGroup.mk (Subtype.ext (D.action_baseChange x))

/-- Every Weyl element has a representative whose matrix components are permutation
matrices. -/
theorem exists_permutation_representative (x : D.upper.principalSeriesBorel.W) :
    ∃ (P : D.upper.G) (hPN : P ∈ normalizer D.upper.principalSeriesBorel.borel.M),
      (QuotientGroup.mk ⟨P, hPN⟩ : Weyl D.upper.principalSeriesBorel.borel.M) = x ∧
      (∀ w i j, D.upper.linearMatrix P i j w * D.upper.linearMatrix P i j w =
        D.upper.linearMatrix P i j w) ∧
      (∀ w j, ∃ i, D.upper.linearMatrix P i j w = 1) ∧
      ∀ Q : StandardLeviShape D.upper.unitary,
        (Quotient.out x : normalizer D.upper.principalSeriesBorel.borel.M).1 ∈
          D.upper.standardLevi Q → P ∈ D.upper.standardLevi Q := by
  classical
  let Y := D.upperMatrixModel
  let σ := Y.weylPerm x
  let y : ∀ w, GeneralLinear n (D.upper.unitary.B w) := fun w => permutation n _ (σ w)
  have hbar : ∀ w j, σ (D.upper.unitary.bar w) j.rev = (σ w j).rev :=
    SimilitudeModel.perm_bar_rev (Y.toHom_out x)
  have hy (w : D.upper.unitary.W) (i j : Fin n) :
      (y w).val i j = if σ w j = i then 1 else 0 :=
    permutation_entry _ _ _ _ _
  have htwist : D.upper.twistPi y =
      MulEquiv.piUnits (AlgebraInvolution.scalarUnits (A := D.upper.unitary.R)
        (1 : D.extension.Lˣ)⁻¹) * y := by
    rw [inv_one, map_one, map_one, one_mul]
    funext w
    apply Units.ext
    ext i j
    have key : (σ (D.upper.unitary.bar w))⁻¹ i.rev = j.rev ↔ σ w j = i := by
      rw [Equiv.Perm.inv_eq_iff_eq, hbar w j, Fin.rev_inj, eq_comm]
    rw [D.upper.twistPi_entry]
    change D.upper.unitary.c w
        ((permutation n _ (σ (D.upper.unitary.bar w)))⁻¹.val j.rev i.rev) =
      (permutation n _ (σ w)).val i j
    rw [permutation_inv, permutation_entry, permutation_entry]
    by_cases hB : σ w j = i
    · simp only [key.mpr hB, hB, ↓reduceIte, map_one]
    · simp only [mt key.mp hB, hB, ↓reduceIte, map_zero]
  have hmem := D.upper.mem_similitudes_of_twistPi htwist
  let P : D.upper.G := ⟨(MulEquiv.piUnits.symm y, 1), hmem⟩
  have hP : Y.toHom P = y := by
    change MulEquiv.piUnits (MulEquiv.piUnits.symm y) = y
    exact MulEquiv.apply_symm_apply _ _
  have hPe (w : D.upper.unitary.W) (i j : Fin n) :
      D.upper.linearMatrix P i j w = if σ w j = i then 1 else 0 := by
    rw [← hy]
    change (Y.toHom P w).val i j = _
    rw [hP]
  have hmono (w : D.upper.unitary.W) : IsMonomial (y w) :=
    ⟨σ w, 1, by rw [map_one, one_mul]⟩
  have hPN : P ∈ normalizer D.upper.principalSeriesBorel.borel.M :=
    Y.mem_normalizer_of_isPiMonomial (by rw [hP]; exact hmono)
  refine ⟨P, hPN, ?_, fun w i j => ?_, fun w j => ⟨σ w j, by rw [hPe]; simp⟩, fun Q hQ => ?_⟩
  · refine (Y.mk_eq_mk_of_inv_mul_mem (x := ⟨P, hPN⟩) (y := Quotient.out x) ?_).trans
      (QuotientGroup.out_eq' x)
    rw [Y.mem_M_iff]
    intro w
    obtain ⟨d, hd⟩ := Y.toHom_out x w
    rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hd]
    change Matrix.IsDiag ((Y.toHom P w)⁻¹ * _).val
    rw [hP]
    have h := isDiag_monomial_conj (isMonomial_inv (hmono w)) (isDiag_diagonalUnits d)
    rw [inv_inv, mul_assoc] at h
    exact h
  · rw [hPe]
    split_ifs <;> simp
  · refine SimilitudeModel.mem_standardLevi_of_perm Q (σ := σ) (fun w => ⟨1, ?_⟩)
      (SimilitudeModel.coordinateBlock_perm_of_mem_standardLevi Q (Y.toHom_out x) hQ)
    rw [map_one, one_mul]
    exact congrFun hP w

/-- A representative with entries `0` and `1` and a `1` in every column, whose Weyl class is
fixed by the generator, is itself fixed: the generator moves it by a diagonal element whose
entries are idempotent units. -/
theorem action_eq_self_of_mem_fixedWeyl {P : D.upper.G}
    (hPN : P ∈ normalizer D.upper.principalSeriesBorel.borel.M)
    (hfix : (QuotientGroup.mk ⟨P, hPN⟩ : Weyl D.upper.principalSeriesBorel.borel.M) ∈
      D.cyclicBorelAction.fixedWeyl)
    (hidem : ∀ w i j, D.upper.linearMatrix P i j w * D.upper.linearMatrix P i j w =
      D.upper.linearMatrix P i j w)
    (hcol : ∀ w j, ∃ i, D.upper.linearMatrix P i j w = 1) : D.action P = P := by
  let Y := D.upperMatrixModel
  have h2 : (QuotientGroup.mk (PrincipalSeries.normalizerMulAut D.action
      D.upper.principalSeriesBorel.borel.M D.action_mem_T_iff ⟨P, hPN⟩) :
        Weyl D.upper.principalSeriesBorel.borel.M) = QuotientGroup.mk ⟨P, hPN⟩ := hfix
  have h4 := QuotientGroup.eq.mp h2
  have h3 : (D.action P)⁻¹ * P ∈ D.upper.principalSeriesBorel.borel.M :=
    Y.mem_M_of_mem_centralizer h4
  obtain ⟨t, ht_def⟩ : ∃ t, t = ((D.action P)⁻¹ * P)⁻¹ := ⟨_, rfl⟩
  have ht : t ∈ D.upper.principalSeriesBorel.borel.M := ht_def ▸ inv_mem h3
  have hAP : D.action P = P * t := by
    rw [ht_def, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hidemA (w : D.upper.unitary.W) (i j : Fin n) :
      (Y.toHom (D.action P) w).val i j * (Y.toHom (D.action P) w).val i j =
        (Y.toHom (D.action P) w).val i j := by
    have he : D.upper.linearMatrix P i j * D.upper.linearMatrix P i j =
        D.upper.linearMatrix P i j := funext fun w' => hidem w' i j
    have he' := congrArg D.coefficientAction he
    rw [map_mul] at he'
    exact congrFun he' w
  have hone (w : D.upper.unitary.W) : Y.toHom t w = 1 := by
    obtain ⟨a, ha⟩ := Y.exists_diagonalUnits ht w
    have hEq : Y.toHom (D.action P) w = Y.toHom P w * Iwasawa.diagonalUnits a := by
      rw [hAP, map_mul, Pi.mul_apply, ha]
    have ha1 (j : Fin n) : a j = 1 := by
      obtain ⟨i, hi1⟩ := hcol w j
      have hent := congrArg
        (fun g : GeneralLinear n (D.upper.unitary.B w) => g.val i j) hEq
      simp only [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.mul_diagonal] at hent
      have hPij : (Y.toHom P w).val i j = 1 := hi1
      rw [hPij, one_mul] at hent
      have hi := hidemA w i j
      rw [hent] at hi
      exact Units.ext (mul_left_cancel₀ (a j).ne_zero (by rw [Units.val_one, mul_one]; exact hi))
    rw [ha, show a = 1 from funext ha1, map_one]
  have ht1 : t = 1 := Y.injective (by rw [map_one]; exact funext hone)
  rw [hAP, ht1, mul_one]

/-- Every Weyl element fixed by the generator comes from the base. -/
theorem exists_weylBaseChange_eq (x : D.upper.principalSeriesBorel.W)
    (hx : x ∈ D.cyclicBorelAction.fixedWeyl) : ∃ w, D.weylBaseChange w = x := by
  obtain ⟨P, hPN, rfl, hidem, hcol, -⟩ := D.exists_permutation_representative x
  have hfix := D.action_eq_self_of_mem_fixedWeyl hPN hx hidem hcol
  obtain ⟨P₀, hP₀⟩ := (D.action_fixed P).mp hfix
  have hP₀N : P₀ ∈ normalizer D.base.principalSeriesBorel.borel.M :=
    D.mem_normalizer_of_baseChange (hP₀ ▸ hPN)
  refine ⟨QuotientGroup.mk ⟨P₀, hP₀N⟩, ?_⟩
  exact congrArg QuotientGroup.mk (Subtype.ext hP₀ :
    (⟨D.baseChange P₀, D.baseChange_mem_normalizer hP₀N⟩ :
      normalizer D.upper.principalSeriesBorel.borel.M) = ⟨P, hPN⟩)

/-- The torus norm, the fixed Weyl group and their compatibility for the full similitude
groups. -/
def normComparison : D.cyclicBorelAction.NormComparison D.base.principalSeriesBorel where
  norm := D.torusNorm
  maps_level t ht := D.torusNorm_mem_hyperspecial t ht
  norm_invariant := MonoidHom.ext fun t => D.torusNorm_torusAutomorphism t
  fixedEquiv := D.cyclicBorelAction.fixedEquivOfHom D.weylBaseChange
    D.weylBaseChange_injective D.weylBaseChange_mem_fixedWeyl D.exists_weylBaseChange_eq
  equivariant w t := by
    induction w using QuotientGroup.induction_on with
    | H x =>
      apply Subtype.ext
      exact D.torusNorm_conj_val x t _

@[simp] theorem normComparison_norm : D.normComparison.norm = D.torusNorm :=
  rfl

theorem normComparison_fixedEquiv_apply (w : D.base.principalSeriesBorel.W) :
    (D.normComparison.fixedEquiv w).val = D.weylBaseChange w :=
  rfl

end Weyl

section Levi

/-! The upper standard Levi subgroup is written `Q` with an equation `Q = extend P`: instance
search on the extended shape itself is slow. -/

variable (P : StandardLeviShape D.base.unitary) (Q : StandardLeviShape D.upper.unitary)


omit [NeZero n] in
/-- Scalar extension preserves and reflects membership in the corresponding standard Levi
subgroups. -/
theorem baseChange_mem_standardLevi_iff (hQ : Q = D.extendStandardLeviShape P) (g : D.base.G) :
    D.baseChange g ∈ D.upper.standardLevi Q ↔ g ∈ D.base.standardLevi P := by
  have hb (w : D.upper.unitary.W) : Q.blocks w = P.blocks (D.componentSource w) := by
    subst hQ
    rfl
  rw [SimilitudeModel.mem_standardLevi_iff_entry, SimilitudeModel.mem_standardLevi_iff_entry]
  constructor
  · intro h v i j hij
    obtain ⟨w, rfl⟩ := D.componentSource_surjective v
    have h' := h w i j (by rw [hb]; exact hij)
    rw [D.toPi_baseChange_apply, map_eq_zero_iff _ (D.componentExtend w).injective] at h'
    exact h'
  · intro h w i j hij
    rw [D.toPi_baseChange_apply, h (D.componentSource w) i j (by rw [← hb]; exact hij),
      map_zero]

theorem action_mem_standardLevi_of_eq (hQ : Q = D.extendStandardLeviShape P) (g : D.upper.G) :
    D.action g ∈ D.upper.standardLevi Q ↔ g ∈ D.upper.standardLevi Q := by
  subst hQ
  exact D.action_mem_extendStandardLevi_iff P g

/-- The generator as a cyclic action on the Borel data of an upper standard Levi subgroup
equal to the scalar extension of a base one. -/
def leviCyclicBorelActionOf (hQ : Q = D.extendStandardLeviShape P) :
    PrincipalSeries.CyclicBorelAction (D.upper.standardLeviPrincipalSeriesBorel Q) :=
  PrincipalSeries.CyclicBorelAction.ofRestrict _ _ _ _ D.action D.degree D.cyclic.pos
    D.action_period (D.action_mem_standardLevi_of_eq P Q hQ) D.action_mem_T_iff
    D.action_mem_N_iff D.action_mem_hyperspecial_iff

theorem leviCyclicBorelActionOf_automorphism (hQ : Q = D.extendStandardLeviShape P) :
    (D.upper.standardLevi Q).subtype.comp
        (D.leviCyclicBorelActionOf P Q hQ).automorphism.toMonoidHom =
      D.action.toMonoidHom.comp (D.upper.standardLevi Q).subtype :=
  rfl

@[simp] theorem leviCyclicBorelActionOf_degree (hQ : Q = D.extendStandardLeviShape P) :
    (D.leviCyclicBorelActionOf P Q hQ).degree = D.degree :=
  rfl

/-- A fixed Weyl element of the full group whose chosen representative lies in an upper
standard Levi subgroup is represented by the scalar extension of an element of the base
standard Levi subgroup. -/
theorem exists_base_representative_of_mem_standardLevi (hQ : Q = D.extendStandardLeviShape P)
    (x : D.upper.principalSeriesBorel.W) (hx : x ∈ D.cyclicBorelAction.fixedWeyl)
    (hout : (Quotient.out x : normalizer D.upper.principalSeriesBorel.borel.M).1 ∈
      D.upper.standardLevi Q) :
    ∃ (n₀ : D.base.G) (hn₀ : n₀ ∈ normalizer D.base.principalSeriesBorel.borel.M),
      n₀ ∈ D.base.standardLevi P ∧
        (QuotientGroup.mk ⟨D.baseChange n₀, D.baseChange_mem_normalizer hn₀⟩ :
          D.upper.principalSeriesBorel.W) = x := by
  obtain ⟨R, hRN, hRx, hidem, hcol, hLevi⟩ := D.exists_permutation_representative x
  have hfix := D.action_eq_self_of_mem_fixedWeyl hRN (by rw [hRx]; exact hx) hidem hcol
  obtain ⟨R₀, hR₀⟩ := (D.action_fixed R).mp hfix
  have hR₀N := D.mem_normalizer_of_baseChange (hR₀ ▸ hRN)
  refine ⟨R₀, hR₀N, (D.baseChange_mem_standardLevi_iff P Q hQ R₀).mp (hR₀ ▸ hLevi Q hout), ?_⟩
  exact (congrArg QuotientGroup.mk (Subtype.ext hR₀ :
    (⟨D.baseChange R₀, D.baseChange_mem_normalizer hR₀N⟩ :
      normalizer D.upper.principalSeriesBorel.borel.M) = ⟨R, hRN⟩)).trans hRx

/-- The torus norm, the fixed Weyl group and their compatibility for an upper standard Levi
subgroup equal to the scalar extension of a base one, restricted from the full groups. -/
def leviNormComparison (hQ : Q = D.extendStandardLeviShape P) :
    (D.leviCyclicBorelActionOf P Q hQ).NormComparison
      (D.base.standardLeviPrincipalSeriesBorel P) :=
  D.normComparison.restrict D.action D.degree D.cyclic.pos D.action_period D.action_mem_T_iff
    D.action_mem_N_iff D.action_mem_hyperspecial_iff (D.upper.standardLevi Q)
    (D.upper.isClosed_standardLevi Q) (D.upper.torus_le_standardLevi Q)
    (D.action_mem_standardLevi_of_eq P Q hQ) (D.base.standardLevi P)
    (D.base.isClosed_standardLevi P) (D.base.torus_le_standardLevi P) D.baseChange
    (D.baseChange_mem_standardLevi_iff P Q hQ)
    (fun _ hx => D.baseChange_mem_normalizer hx)
    (fun _ ht => D.baseChange_mem_T ht)
    (fun _ ht => D.mem_T_of_baseChange_mem ht)
    D.action_baseChange
    (fun _ hc => D.upperMatrixModel.mem_M_of_mem_centralizer hc)
    (fun _ hc => D.baseMatrixModel.mem_M_of_mem_centralizer hc)
    D.upperMatrixModel.M_le_centralizer
    D.baseMatrixModel.M_le_centralizer
    (fun _ => rfl)
    (fun x hx hout => D.exists_base_representative_of_mem_standardLevi P Q hQ x hx hout)

theorem leviNormComparison_norm_apply (hQ : Q = D.extendStandardLeviShape P)
    (t : (D.upper.standardLeviPrincipalSeriesBorel Q).borel.M) :
    (D.base.standardLeviTorusInclusion P).toFun ((D.leviNormComparison P Q hQ).norm.toFun t) =
      D.torusNorm ((D.upper.standardLeviTorusInclusion Q).toFun t) :=
  rfl

end Levi

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
