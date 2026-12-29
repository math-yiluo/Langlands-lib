import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction
import Langlands.Stabilization.Local.Weighted.LeviHeightProof
import Langlands.Stabilization.Local.SpectralMeasureProof
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicJacobian
import Langlands.Topology.LocallyProfiniteProof

/-! # Twisted induction by restriction to a compact subgroup -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral Weighted
open Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v w

namespace CompactInduction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
  (τ : TemperedOmega.{u} M)

local notation "G₀" => rationalPoints X.G
local notation "M₀" => rationalPoints M.G
local notation "α₀" => rationalPoints.mapEquiv X.α
local notation "β₀" => rationalPoints.mapEquiv M.α

/-! ## Ordinary coordinates and the Iwasawa decomposition -/

private theorem originU (a : L.L.chart.U) :
    L.L.z * α₀ a.val = (L.L.chart.adU 1 a).val * L.L.z := by
  have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j 1) a.val
  rw [← L.L.chart.restrict, L.L.origin, map_one, one_mul] at h
  exact h

private def ordinary (q : M₀ × L.L.chart.U) : G₀ := L.L.chart.i q.1 * q.2.val

private theorem embedding : IsClosedEmbedding (ordinary L) := by
  let h := (Homeomorph.refl M₀).prodCongr (L.L.chart.adU 1).symm.toHomeomorph
  have he : ordinary L = (Homeomorph.mulRight L.L.z⁻¹) ∘
      (fun q : M₀ × L.L.chart.U => (rationalTwist X.α).right (L.L.chart.j q.1) q.2.val) ∘ h := by
    funext q
    change L.L.chart.i q.1 * q.2.val =
      L.L.chart.j q.1 * α₀ ((L.L.chart.adU 1).symm q.2).val * L.L.z⁻¹
    rw [L.L.origin, mul_assoc _ L.L.z, originU, ContinuousMulEquiv.apply_symm_apply,
      ← mul_assoc, mul_inv_cancel_right]
  rw [he]
  exact (Homeomorph.mulRight _).isClosedEmbedding.comp (L.L.chart.product.comp h.isClosedEmbedding)

private theorem commuteU (m : M₀) (a : L.L.chart.U) :
    ∃ b : L.L.chart.U, a.val * L.L.chart.i m = L.L.chart.i m * b.val := by
  obtain ⟨b, rfl⟩ := (L.L.chart.adU m).surjective a
  refine ⟨L.L.chart.adU 1 b, ?_⟩
  have h := (rationalTwist X.α).right_eq_left_ad (L.L.chart.j m) b.val
  rw [← L.L.chart.restrict, L.L.origin] at h
  change L.L.chart.i m * L.L.z * α₀ b.val = (L.L.chart.adU m b).val * (L.L.chart.i m * L.L.z) at h
  rw [mul_assoc, originU, ← mul_assoc, ← mul_assoc] at h
  exact (mul_right_cancel h).symm

private theorem decompose (x : G₀) :
    ∃ (m : M₀) (a : L.L.chart.U) (k : G₀), k ∈ L.L.chart.K ∧ x = L.L.chart.i m * a.val * k := by
  let S := Set.range (ordinary L) * (L.L.chart.K : Set G₀)
  have hc : IsClosed S := (embedding L).isClosed_range.mul_right_of_isCompact L.L.chart.compact
  have hx : x ∈ S := by
    by_contra hn
    let : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
    let : SecondCountableTopology L.L.chart.K := IsEmbedding.subtypeVal.secondCountableTopology
    have hp := hc.isOpen_compl.measure_pos X.D.dg ⟨x, hn⟩
    let p := fun q : M₀ × (L.L.chart.U × L.L.chart.K) => L.L.chart.i q.1 * L.L.chart.uk q.2
    have hp' : Continuous p := L.L.chart.i.continuous.comp continuous_fst |>.mul
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
    have he : p ⁻¹' Sᶜ = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro q hn'
      exact hn' ⟨_, ⟨(q.1, q.2.1), rfl⟩, _, q.2.2.property, mul_assoc _ _ _⟩
    have hw : X.D.dg = (M.D.dg.prod (L.L.chart.du.prod L.L.chart.dk)).map p := L.measures.iwasawa
    rw [hw, Measure.map_apply hp'.measurable hc.measurableSet.compl, he, measure_empty] at hp
    exact lt_irrefl _ hp
  obtain ⟨_, ⟨q, rfl⟩, k, hk, hx⟩ := hx
  exact ⟨q.1, q.2, k, hk, hx.symm⟩

/-! ## The Levi height of an Iwasawa decomposition -/

private theorem finite_image {A B : Type*} [TopologicalSpace A] {f : A → B}
    (hf : IsLocallyConstant f) {C : Set A} (hC : IsCompact C) : (f '' C).Finite := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  rw [← Set.range_domRestrict]
  exact (hf.comp_continuous continuous_subtype_val).range_finite

private theorem zero_of_multiples {D : Type*} [AddCommGroup D] [Module ℝ D]
    {A : AddSubgroup D} (x : A) {S : Set A} (hs : S.Finite)
    (h : ∀ n : ℕ, n • x ∈ S) : x = 0 := by
  apply Subtype.ext
  change x.val = 0
  by_contra hx
  have hi : Function.Injective (fun n : ℕ => (n : ℝ) • x.val) :=
    (smul_left_injective ℝ hx).comp Nat.cast_injective
  apply Set.infinite_range_of_injective hi
  apply (hs.image Subtype.val).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨n • x, h n, (Nat.cast_smul_eq_nsmul ℝ n x.val).symm⟩

private theorem height_lc (X : SourceSpace F) : IsLocallyConstant (twistedHeight X.α).height := by
  exact (twistedHeight X.α).loc.comp ((twistedHeight X.α).origin + ·)

private theorem height_one (X : SourceSpace F) : (twistedHeight X.α).height 1 = 0 := by
  simpa using (twistedHeight_mul X.α 1 1).symm

private theorem height_pow (X : SourceSpace F) (x : rationalPoints X.G) (n : ℕ) :
    (twistedHeight X.α).height (x ^ n) = n • (twistedHeight X.α).height x := by
  induction n with
  | zero => rw [pow_zero, height_one, zero_smul]
  | succ n ih => rw [pow_succ, twistedHeight_mul, ih, succ_nsmul]

private theorem height_compact (k : G₀) (hk : k ∈ L.L.chart.K) :
    (twistedHeight X.α).height k = 0 := by
  apply zero_of_multiples _ (finite_image (height_lc X) L.L.chart.compact)
  exact fun n => ⟨_, L.L.chart.K.pow_mem hk n, height_pow X k n⟩

private theorem height_levi_compact (m : M₀) (a : L.L.chart.U)
    (h : L.L.chart.i m * a.val ∈ L.L.chart.K) : (twistedHeight M.α).height m = 0 := by
  have hp (n : ℕ) : ∃ b : L.L.chart.U, L.L.chart.i (m ^ n) * b.val ∈ L.L.chart.K := by
    induction n with
    | zero => exact ⟨1, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := commuteU L m b
      refine ⟨c * a, ?_⟩
      have hh := L.L.chart.K.mul_mem hb h
      rw [← mul_assoc, mul_assoc _ b.val, hc] at hh
      simpa only [pow_succ, map_mul, Subgroup.coe_mul, mul_assoc] using hh
  have hf := finite_image ((height_lc M).comp_continuous
    (continuous_fst : Continuous (Prod.fst : M₀ × L.L.chart.U → M₀)))
    ((embedding L).isCompact_preimage L.L.chart.compact)
  apply zero_of_multiples _ hf
  intro n
  obtain ⟨b, hb⟩ := hp n
  exact ⟨(m ^ n, b), hb, height_pow M m n⟩

private def parHeight (x : G₀) : Λ :=
  e ((twistedHeight M.α).height (decompose L x).choose)

section
omit [Module ℝ E]

private theorem parHeight_eq (m : M₀) (a : L.L.chart.U) (k : G₀) (hk : k ∈ L.L.chart.K) :
    parHeight L e (L.L.chart.i m * a.val * k) = e ((twistedHeight M.α).height m) := by
  unfold parHeight
  have h := decompose L (L.L.chart.i m * a.val * k)
  obtain ⟨b, l, hl, he⟩ := h.choose_spec
  let n := h.choose
  change L.L.chart.i m * a.val * k = L.L.chart.i n * b.val * l at he
  obtain ⟨c, hc⟩ := commuteU L (n⁻¹ * m) b⁻¹
  have hmem : L.L.chart.i (n⁻¹ * m) * (c * a).val ∈ L.L.chart.K := by
    have he' : L.L.chart.i (n⁻¹ * m) * (c * a).val = l * k⁻¹ := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← hc, Subgroup.coe_inv, map_mul, map_inv]
      have hl' : l = (L.L.chart.i n * b.val)⁻¹ * (L.L.chart.i m * a.val * k) := by
        rw [he, inv_mul_cancel_left]
      rw [hl']
      group
    rw [he']
    exact L.L.chart.K.mul_mem hl (L.L.chart.K.inv_mem hk)
  have hh := height_levi_compact L _ _ hmem
  have hz := twistedHeight_mul M.α n (n⁻¹ * m)
  rw [mul_inv_cancel_left, hh, add_zero] at hz
  exact congrArg e hz.symm

private theorem parHeight_lc : IsLocallyConstant (parHeight L e) := by
  intro S
  rw [← isClosed_compl_iff]
  let f := fun q : M₀ × L.L.chart.U => e ((twistedHeight M.α).height q.1)
  have hf : IsLocallyConstant f := ((height_lc M).comp e).comp_continuous continuous_fst
  have he : (parHeight L e ⁻¹' S)ᶜ = ordinary L '' (f ⁻¹' S)ᶜ * (L.L.chart.K : Set G₀) := by
    ext x
    constructor
    · intro hx
      obtain ⟨m, a, k, hk, rfl⟩ := decompose L x
      refine ⟨_, ⟨(m,a), ?_, rfl⟩, k, hk, rfl⟩
      change parHeight L e _ ∉ S at hx
      rw [parHeight_eq L e m a k hk] at hx
      exact hx
    · rintro ⟨_, ⟨⟨m, a⟩, ha, rfl⟩, k, hk, rfl⟩
      change parHeight L e (L.L.chart.i m * a.val * k) ∉ S
      rw [parHeight_eq L e m a k hk]
      exact ha
  rw [he]
  exact ((embedding L).isClosedMap _ (hf S).isClosed_compl).mul_right_of_isCompact L.L.chart.compact

private theorem parHeight_K (k : G₀) (hk : k ∈ L.L.chart.K) : parHeight L e k = 0 := by
  simpa only [map_one, Subgroup.coe_one, one_mul, height_one, map_zero] using
    parHeight_eq L e 1 1 k hk

private theorem parHeight_mul (m : M₀) (a : L.L.chart.U) (x : G₀) :
    parHeight L e (L.L.chart.i m * a.val * x) =
      e ((twistedHeight M.α).height m) + parHeight L e x := by
  obtain ⟨n, b, k, hk, rfl⟩ := decompose L x
  obtain ⟨c, hc⟩ := commuteU L n a
  have he : L.L.chart.i m * a.val * (L.L.chart.i n * b.val * k) =
      L.L.chart.i (m * n) * (c * b).val * k := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ a.val, hc, map_mul, Subgroup.coe_mul]
    simp only [mul_assoc]
  rw [he, parHeight_eq L e _ _ _ hk, parHeight_eq L e _ _ _ hk, twistedHeight_mul, map_add]

end

/-! ## Realization on the sections at parameter zero -/

private theorem phase_sum (x y : Λ) (s : RealTorus Λ) :
    phase (x + y) s = phase x s * phase y s := by
  simp only [phase, AddSubgroup.coe_add, map_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem zero_phase (s : RealTorus Λ) : phase 0 s = 1 := by simp [phase]

private theorem extK {s : RealTorus Λ} {f g : sections L e τ s}
    (h : ∀ k ∈ L.L.chart.K, f.val k = g.val k) : f = g := by
  apply Subtype.ext
  funext x
  obtain ⟨m, a, k, hk, rfl⟩ := decompose L x
  rw [f.property.2 m a k, g.property.2 m a k, h k hk]

private def shift (s t : RealTorus Λ) : sections L e τ s →ₗ[ℂ] sections L e τ t where
  toFun f := ⟨fun x => phase (parHeight L e x) (t - s) • f.val x, by
    refine ⟨(parHeight_lc L e).comp₂ f.property.1 (fun y v => phase y (t - s) • v), ?_⟩
    intro m a x
    dsimp only
    rw [parHeight_mul, phase_sum, f.property.2, map_smul, smul_smul, smul_smul]
    congr 1
    unfold inducingFactor
    have ht (y : Λ) : phase y t = phase y (t - s) * phase y s := by
      rw [← phase_add, sub_add_cancel]
    rw [ht]
    ring⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    exact smul_add _ (f.val x) (g.val x)
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact smul_comm _ c (f.val x)

private theorem shift_K (s t : RealTorus Λ) (f : sections L e τ s) (k : G₀)
    (hk : k ∈ L.L.chart.K) : (shift L e τ s t f).val k = f.val k := by
  change phase (parHeight L e k) (t - s) • f.val k = _
  rw [parHeight_K L e k hk, zero_phase, one_smul]

private def picture (s : RealTorus Λ) : sections L e τ 0 ≃ₗ[ℂ] sections L e τ s where
  toLinearMap := shift L e τ 0 s
  invFun := shift L e τ s 0
  left_inv f := by
    apply extK
    intro k hk
    exact (shift_K L e τ _ _ _ k hk).trans (shift_K L e τ _ _ f k hk)
  right_inv f := by
    apply extK
    intro k hk
    exact (shift_K L e τ _ _ _ k hk).trans (shift_K L e τ _ _ f k hk)

private theorem picture_unique : ∃! R, SameRestriction L e τ R := by
  refine ⟨picture L e τ, fun s => shift_K L e τ 0 s, ?_⟩
  intro R hR
  funext s
  apply LinearEquiv.ext
  intro f
  exact extK L e τ (fun k hk => (hR s f k hk).trans (shift_K L e τ _ _ f k hk).symm)

variable (R : ∀ s, sections L e τ 0 ≃ₗ[ℂ] sections L e τ s)

private theorem picture_eval (hR : SameRestriction L e τ R) (s : RealTorus Λ)
    (f : sections L e τ 0) (x : G₀) : (R s f).val x = phase (parHeight L e x) s • f.val x := by
  have he := (picture_unique L e τ).unique hR
    (show SameRestriction L e τ (picture L e τ) from fun t => shift_K L e τ 0 t)
  rw [he]
  change phase (parHeight L e x) (s - 0) • f.val x = _
  rw [sub_zero]

/-! ## Admissibility of the transported right action -/

private def translate (s : RealTorus Λ) (g : G₀) : Module.End ℂ (sections L e τ s) where
  toFun f := ⟨fun x => f.val (x * g), by
    refine ⟨f.property.1.comp_continuous (continuous_id.mul continuous_const), ?_⟩
    intro m a x
    dsimp only
    rw [mul_assoc _ x g, f.property.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def action (s : RealTorus Λ) : Representation ℂ G₀ (sections L e τ 0) where
  toFun g := (R s).symm.toLinearMap.comp ((translate L e τ s g).comp (R s).toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro f
    change (R s).symm (translate L e τ s 1 (R s f)) = f
    apply (R s).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    funext x
    exact congrArg (R s f).val (mul_one x)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    change (R s).symm (translate L e τ s (g * h) (R s f)) =
      (R s).symm (translate L e τ s g (R s ((R s).symm (translate L e τ s h (R s f)))))
    rw [LinearEquiv.apply_symm_apply]
    congr 1
    apply Subtype.ext
    funext x
    exact congrArg (R s f).val (mul_assoc x g h).symm

private theorem action_eval (s : RealTorus Λ) (g : G₀) (f : sections L e τ 0) (x : G₀) :
    (R s (action L e τ R s g f)).val x = (R s f).val (x * g) := by
  change (R s ((R s).symm (translate L e τ s g (R s f)))).val x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem open_basis (X : SourceSpace F) : NonarchimedeanGroup (rationalPoints X.G) where
  is_nonarchimedean U hU := by
    obtain ⟨K, _, hK⟩ :=
      ((Langlands.Topology.LocallyProfiniteProof.vanDantzig (rationalPoints X.G)).mp
        Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K, hK⟩

private theorem action_smooth (s : RealTorus Λ) : IsSmooth (action L e τ R s) := by
  intro f
  let S := {q : G₀ × G₀ | (R s f).val (q.1 * q.2) = (R s f).val q.1}
  have hf := (R s f).property.1
  have ho : IsOpen S := ((hf.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
    (hf.comp_continuous continuous_fst)) {p | p.1 = p.2}
  have hs : (L.L.chart.K : Set G₀) ×ˢ ({1} : Set G₀) ⊆ S := by
    rintro ⟨x,g⟩ ⟨_, hg⟩
    change g = 1 at hg
    change (R s f).val (x*g) = (R s f).val x
    rw [hg, mul_one]
  obtain ⟨U,W,_,hw,hU,hW,hu⟩ := generalized_tube_lemma L.L.chart.compact isCompact_singleton ho hs
  let : NonarchimedeanGroup G₀ := open_basis X
  obtain ⟨J,hJ⟩ := NonarchimedeanGroup.is_nonarchimedean W (hw.mem_nhds (hW rfl))
  refine ⟨J, ?_⟩
  intro g
  change action L e τ R s g.val f = f
  apply (R s).injective
  apply extK
  intro k hk
  rw [action_eval]
  exact hu (a := (k, g.val)) ⟨hU hk, hJ g.property⟩

private theorem root_ne (m : M₀) : (L.L.chart.root m : ℂ) ≠ 0 := by
  exact_mod_cast (L.L.chart.positive m).ne'

private theorem factor_one (s : RealTorus Λ) : inducingFactor L e s 1 = 1 := by
  rw [inducingFactor, height_one, map_zero, zero_phase, div_self (root_ne L 1), one_mul]

private theorem factor_lc (s : RealTorus Λ) : IsLocallyConstant (inducingFactor L e s) :=
  L.L.chart.smooth.comp₂ (height_lc M) (fun r h =>
    (r : ℂ) / (L.L.chart.root 1 : ℂ) * phase (e h) s)

private theorem eval_group (s : RealTorus Λ) (J : OpenSubgroup G₀) (x : G₀) :
    ∃ H : OpenSubgroup M₀, ∀ m ∈ H,
      inducingFactor L e s m = 1 ∧ x⁻¹ * L.L.chart.i m * x ∈ J := by
  let : NonarchimedeanGroup M₀ := open_basis M
  apply NonarchimedeanGroup.is_nonarchimedean
    {m | inducingFactor L e s m = 1 ∧ x⁻¹ * L.L.chart.i m * x ∈ J}
  have hc : Continuous (fun m => x⁻¹ * L.L.chart.i m * x) :=
    (continuous_const.mul L.L.chart.i.continuous).mul continuous_const
  exact (((factor_lc L e s).isOpen_fiber 1).inter (J.isOpen.preimage hc)).mem_nhds
    ⟨factor_one L e s, by simp⟩

private theorem action_admissible (s : RealTorus Λ) : IsAdmissible (action L e τ R s) := by
  refine ⟨action_smooth L e τ R s, ?_⟩
  intro J
  let D := fixedVectors (action L e τ R s) J.toSubgroup
  have hfix (f : D) (x g : G₀) (hg : g ∈ J) :
      (R s f.val).val (x * g) = (R s f.val).val x := by
    have he : action L e τ R s g f.val = f.val := f.property ⟨g, hg⟩
    rw [← action_eval, he]
  let U := fun x : G₀ => {k : G₀ | x⁻¹ * k ∈ J}
  have ho (x) : IsOpen (U x) := J.isOpen.preimage (continuous_const.mul continuous_id)
  have hcov : (L.L.chart.K : Set G₀) ⊆ ⋃ x, U x := by
    intro k _
    exact Set.mem_iUnion.mpr ⟨k, by simp [U]⟩
  obtain ⟨S, hS⟩ := L.L.chart.compact.elim_finite_subcover U ho hcov
  choose H hH using eval_group L e s J
  let W := fun x : S => fixedVectors τ.π.representation (H x.val).toSubgroup
  have hval (f : D) (x : S) : (R s f.val).val x.val ∈ W x := by
    intro m
    change τ.π.representation m.val ((R s f.val).val x.val) = _
    obtain ⟨hm, hj⟩ := hH x.val m.val m.property
    have he := hfix f x.val _ hj
    rw [← mul_assoc, mul_inv_cancel_left] at he
    have ht := (R s f.val).property.2 m.val 1 x.val
    rw [Subgroup.coe_one, mul_one, he, hm, one_smul] at ht
    exact ht.symm
  let ev : D →ₗ[ℂ] ((x : S) → W x) := {
    toFun f x := ⟨_, hval f x⟩
    map_add' f g := by
      funext x
      apply Subtype.ext
      change (R s (f.val + g.val)).val x.val = _
      rw [map_add]
      rfl
    map_smul' c f := by
      funext x
      apply Subtype.ext
      change (R s (c • f.val)).val x.val = _
      rw [map_smul]
      rfl }
  let : ∀ x : S, Module.Finite ℂ (W x) := fun x => τ.admissible.2 (H x.val)
  refine Module.Finite.of_injective ev ?_
  intro f g he
  apply Subtype.ext
  apply (R s).injective
  apply extK
  intro k hk
  obtain ⟨x, hx, hj⟩ := Set.mem_iUnion₂.mp (hS hk)
  have hev : (R s f.val).val x = (R s g.val).val x :=
    congrArg Subtype.val (congrFun he ⟨x, hx⟩)
  have hv (u : D) := hfix u x (x⁻¹ * k) hj
  simp only [mul_inv_cancel_left] at hv
  exact (hv f).trans (hev.trans (hv g).symm)

/-! ## Transport of sections by the twisted origin -/

/-- Conjugating the twisted element with coordinate `m` by `m` gives `β₀ m`.
The conjugate automorphisms of the radical have the same Haar scale. -/
private theorem root_auto (m : M₀) : L.L.chart.root (β₀ m) = L.L.chart.root m := by
  let : SecondCountableTopology L.L.chart.U := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace L.L.chart.U := L.L.chart.closed.locallyCompactSpace
  have hc : (rationalTwist M.α).conj m m = β₀ m := by
    change m⁻¹ * m * β₀ m = _
    rw [inv_mul_cancel, one_mul]
  rw [← hc]
  obtain ⟨u, hu⟩ := L.L.chart.exists_adU_intertwiner m m
  have he := (L.L.chart.modulus ((rationalTwist M.α).conj m m)).symm.trans
    (ParabolicChart.conjugate_scale L.L.chart.du u (L.L.chart.adU m).continuous
      (L.L.chart.adU _).continuous hu (L.L.chart.modulus m))
  apply (sq_eq_sq₀ zero_le zero_le).mp
  apply ParabolicChart.scale_unique L.L.chart.du
  simpa only [ENNReal.coe_pow] using he

private theorem factor_auto (s : RealTorus Λ) (m : M₀) :
    inducingFactor L e s (β₀ m) = inducingFactor L e s m := by
  have hh : (twistedHeight M.α).height (β₀ m) = (twistedHeight M.α).height m :=
    twistedHeight_auto M.α m
  rw [inducingFactor, inducingFactor, root_auto, hh]

private def point : G₀ ≃ₜ G₀ where
  toFun x := L.L.z * α₀ x
  invFun x := (α₀).symm (L.L.z⁻¹ * x)
  left_inv x := by
    dsimp only
    rw [inv_mul_cancel_left, MulEquiv.symm_apply_apply]
  right_inv x := by
    dsimp only
    rw [MulEquiv.apply_symm_apply, mul_inv_cancel_left]
  continuous_toFun := continuous_const.mul (continuous_rationalPointMap F X.α.hom.hom.hom)
  continuous_invFun := (continuous_rationalPointMap F X.α.inv.hom.hom).comp
    (continuous_const.mul continuous_id)

private theorem point_mul (x g : G₀) : point L (x * g) = point L x * α₀ g := by
  change L.L.z * α₀ (x * g) = L.L.z * α₀ x * α₀ g
  rw [map_mul, mul_assoc]

private theorem point_par (m : M₀) (a : L.L.chart.U) (x : G₀) :
    point L (L.L.chart.i m * a.val * x) =
      L.L.chart.i (β₀ m) * (L.L.chart.adU 1 a).val * point L x := by
  have h := L.L.chart.right 1 m
  change L.L.chart.j (1 * β₀ m) = L.L.chart.j 1 * α₀ (L.L.chart.i m) at h
  rw [one_mul, L.L.origin, L.L.origin, map_one, one_mul] at h
  change L.L.z * α₀ (L.L.chart.i m * a.val * x) = _ * (L.L.z * α₀ x)
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← h, mul_assoc _ L.L.z,
    originU, ← mul_assoc, mul_assoc _ L.L.z]

private theorem omega_lc (X : SourceSpace F) :
    IsLocallyConstant fun x => (X.D.ω x : ℂ) := by
  let : NonarchimedeanGroup (rationalPoints X.G) := open_basis X
  apply RankinSelberg.isLocallyConstant_of_continuous_complex_character
  apply Units.continuous_iff.mpr
  refine ⟨X.D.continuous, ?_⟩
  simpa only [Function.comp_def, map_inv] using X.D.continuous.comp continuous_inv

private def fiber (x : G₀) : τ.π ≃ₗ[ℂ] τ.π :=
  τ.A.trans (LinearEquiv.smulOfUnit (Units.mk0 ((X.D.ω x : ℂ) * (L.L.chart.root 1 : ℂ))
    (mul_ne_zero (X.D.ω x).ne_zero (root_ne L 1))))

private theorem fiber_apply (x : G₀) (v : τ.π) :
    fiber L τ x v = ((X.D.ω x : ℂ) * (L.L.chart.root 1 : ℂ)) • τ.A v := rfl

private theorem fiber_par (s : RealTorus Λ) (m : M₀) (a : L.L.chart.U) (x : G₀) (v : τ.π) :
    fiber L τ (L.L.chart.i m * a.val * x) (inducingFactor L e s m • τ.π.representation m v) =
      inducingFactor L e s (β₀ m) • τ.π.representation (β₀ m) (fiber L τ x v) := by
  have hi : X.D.ω (L.L.chart.i m) = M.D.ω m := by
    rw [L.measures.character]
    rfl
  have hu : X.D.ω a.val = 1 := L.measures.radical a.property
  rw [fiber_apply, fiber_apply, map_mul, map_mul, hi, hu, mul_one, Units.val_mul,
    factor_auto, map_smul, map_smul, τ.intertwines]
  simp only [smul_smul]
  congr 1
  ring

/-- The pointwise transport both preserves and reflects the section conditions. -/
private theorem transport (s : RealTorus Λ) (f g : G₀ → τ.π)
    (h : ∀ x, g (point L x) = fiber L τ x (f x)) :
    f ∈ sections L e τ s ↔ g ∈ sections L e τ s := by
  constructor
  · rintro ⟨hf, cf⟩
    constructor
    · have hl : IsLocallyConstant (g ∘ point L) := by
        rw [show g ∘ point L = fun x => ((X.D.ω x : ℂ) * (L.L.chart.root 1 : ℂ)) •
            τ.A (f x) from funext fun x => (h x).trans (fiber_apply L τ x _)]
        exact (omega_lc X).comp₂ hf (fun c v => (c * (L.L.chart.root 1 : ℂ)) • τ.A v)
      simpa only [Function.comp_def, Homeomorph.apply_symm_apply] using
        hl.comp_continuous (point L).symm.continuous
    · intro n b y
      obtain ⟨m, rfl⟩ := (β₀).surjective n
      obtain ⟨a, rfl⟩ := (L.L.chart.adU 1).surjective b
      obtain ⟨x, rfl⟩ := (point L).surjective y
      rw [← point_par, h, h, cf, fiber_par]
  · rintro ⟨hg, cg⟩
    constructor
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro x
      have hl : IsLocallyConstant (g ∘ point L) := hg.comp_continuous (point L).continuous
      filter_upwards [hl.eventually_eq x, (omega_lc X).eventually_eq x] with y hy hw
      apply (fiber L τ x).injective
      change g (point L y) = g (point L x) at hy
      rw [h, h, fiber_apply, fiber_apply, hw] at hy
      exact hy
    · intro m a x
      apply (fiber L τ (L.L.chart.i m * a.val * x)).injective
      rw [← h, point_par, cg, h, fiber_par]

private def forward (s : RealTorus Λ) : Module.End ℂ (sections L e τ s) where
  toFun f := ⟨fun y => fiber L τ ((point L).symm y) (f.val ((point L).symm y)), by
    apply (transport L e τ s f.val _ ?_).mp f.property
    intro x
    simp only [Homeomorph.symm_apply_apply]⟩
  map_add' f g := by
    apply Subtype.ext
    funext y
    exact map_add (fiber L τ ((point L).symm y)) (f.val _) (g.val _)
  map_smul' c f := by
    apply Subtype.ext
    funext y
    exact map_smul (fiber L τ ((point L).symm y)) c (f.val _)

private theorem forward_eval (s : RealTorus Λ) (f : sections L e τ s) (x : G₀) :
    (forward L e τ s f).val (point L x) = fiber L τ x (f.val x) := by
  change fiber L τ ((point L).symm (point L x)) (f.val ((point L).symm (point L x))) = _
  rw [Homeomorph.symm_apply_apply]

private theorem forward_bijective (s : RealTorus Λ) : Function.Bijective (forward L e τ s) := by
  constructor
  · intro f g he
    apply Subtype.ext
    funext x
    apply (fiber L τ x).injective
    rw [← forward_eval L e τ s f, ← forward_eval L e τ s g, he]
  · intro g
    let f := fun x => (fiber L τ x).symm (g.val (point L x))
    have hf : ∀ x, g.val (point L x) = fiber L τ x (f x) :=
      fun x => ((fiber L τ x).apply_symm_apply _).symm
    refine ⟨⟨f, (transport L e τ s f g.val hf).mpr g.property⟩, ?_⟩
    apply Subtype.ext
    funext y
    obtain ⟨x, rfl⟩ := (point L).surjective y
    rw [forward_eval]
    exact (hf x).symm

/-! ## The two operators and their characterization -/

private def induced : InducedAction Λ G₀ (sections L e τ 0) where
  ρ := action L e τ R
  admissible := action_admissible L e τ R
  origin s := (R s).symm.toLinearMap.comp ((forward L e τ s).comp (R s).toLinearMap)

private theorem origin_eval (s : RealTorus Λ) (f : sections L e τ 0) (x : G₀) :
    (R s ((induced L e τ R).origin s f)).val (point L x) = fiber L τ x ((R s f).val x) := by
  change (R s ((R s).symm (forward L e τ s (R s f)))).val (point L x) = _
  rw [LinearEquiv.apply_symm_apply, forward_eval]

private theorem action_laws : Induces L e τ R (induced L e τ R) := by
  refine ⟨action_eval L e τ R, ?_⟩
  intro s d f x m y he
  have hc : x * d = L.L.chart.i m * (1 : L.L.chart.U).val * point L y := by
    change x * d = L.L.chart.j m * α₀ y at he
    rw [he, L.L.origin, Subgroup.coe_one, mul_one, mul_assoc]
    rfl
  change (R s (action L e τ R s d ((induced L e τ R).origin s f))).val x = _
  rw [action_eval, hc, (R s ((induced L e τ R).origin s f)).property.2, origin_eval,
    fiber_apply, map_smul, smul_smul, inducingFactor]
  congr 1
  have hn := root_ne L 1
  field_simp

private theorem induced_unique : ∃! P, Induces L e τ R P := by
  refine ⟨induced L e τ R, action_laws L e τ R, ?_⟩
  intro P hP
  have hQ := action_laws L e τ R
  have hr : P.ρ = (induced L e τ R).ρ := by
    funext s
    apply MonoidHom.ext
    intro d
    apply LinearMap.ext
    intro f
    apply (R s).injective
    apply Subtype.ext
    funext x
    rw [hP.1, hQ.1]
  have ho : P.origin = (induced L e τ R).origin := by
    funext s
    apply LinearMap.ext
    intro f
    apply (R s).injective
    apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := (point L).surjective x
    have hy : point L y * 1 = (rationalTwist X.α).right (L.L.chart.j 1) y := by
      rw [mul_one, L.L.origin, map_one, one_mul]
      rfl
    have he := (hP.2 s 1 f _ 1 y hy).trans (hQ.2 s 1 f _ 1 y hy).symm
    rw [hP.1, hQ.1, mul_one] at he
    exact he
  cases P
  simp only [induced] at hr ho ⊢
  subst_vars
  rfl

private theorem origin_bijective (s : RealTorus Λ) :
    Function.Bijective ((induced L e τ R).origin s) :=
  (R s).symm.bijective.comp ((forward_bijective L e τ s).comp (R s).bijective)

private theorem twisted_covariance (s : RealTorus Λ) (g : G₀) (f : sections L e τ 0) :
    (induced L e τ R).ρ s (α₀ g) ((induced L e τ R).origin s f) =
      (X.D.ω g : ℂ) • (induced L e τ R).origin s ((induced L e τ R).ρ s g f) := by
  apply (R s).injective
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ := (point L).surjective y
  have h := (action_laws L e τ R).1
  rw [h, ← point_mul, origin_eval, map_smul, Submodule.coe_smul, Pi.smul_apply,
    origin_eval, h, fiber_apply, fiber_apply, map_mul, Units.val_mul, smul_smul]
  congr 1
  ring

private theorem compact_action (hR : SameRestriction L e τ R) (s : RealTorus Λ) (k : G₀)
    (hk : k ∈ L.L.chart.K) : (induced L e τ R).ρ s k = (induced L e τ R).ρ 0 k := by
  apply LinearMap.ext
  intro f
  apply extK
  intro x hx
  have h := (action_laws L e τ R).1
  rw [← hR s _ x hx, ← hR 0 ((induced L e τ R).ρ 0 k f) x hx, h, h,
    hR s f _ (L.L.chart.K.mul_mem hx hk), hR 0 f _ (L.L.chart.K.mul_mem hx hk)]

/-! ## Finite frequency sets over compact subsets -/

private theorem twisted_eval (hR : SameRestriction L e τ R) (s : RealTorus Λ)
    (d : G₀) (f : sections L e τ 0) (k : G₀) (hk : k ∈ L.L.chart.K) :
    let y := (point L).symm (k * d)
    ((induced L e τ R).ρ s d ((induced L e τ R).origin s f)).val k =
      phase (parHeight L e y) s • fiber L τ y (f.val y) := by
  intro y
  rw [← hR s _ k hk, (action_laws L e τ R).1]
  have he : k * d = point L y := ((point L).apply_symm_apply _).symm
  rw [he, origin_eval, picture_eval L e τ R hR, map_smul]

/-- Restriction detects operator identities even when its image is a proper subspace. -/
private def restriction : sections L e τ 0 →ₗ[ℂ] (L.L.chart.K → τ.π) where
  toFun f k := f.val k.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A single frequency on restriction to the compact subgroup. -/
private def slice (d : G₀) (y : Λ) : sections L e τ 0 →ₗ[ℂ] (L.L.chart.K → τ.π) :=
  LinearMap.pi fun k =>
    let x := (point L).symm (k.val * d)
    if parHeight L e x = y then
      (fiber L τ x).toLinearMap.comp ((LinearMap.proj x).comp (sections L e τ 0).subtype)
    else 0

private theorem polynomial (hR : SameRestriction L e τ R) (C : Set G₀) (hC : IsCompact C) :
    ∃ A : Finset Λ, ∀ d ∈ C, ∃ T : Λ → Module.End ℂ (sections L e τ 0), ∀ s,
      ((induced L e τ R).ρ s d).comp ((induced L e τ R).origin s) =
        ∑ y ∈ A, phase y s • T y := by
  have hf := finite_image (parHeight_lc L e)
    ((L.L.chart.compact.mul hC).image (point L).symm.continuous)
  have hi : Function.Injective (restriction L e τ) := by
    intro f g h
    exact extK L e τ fun k hk => congrFun h ⟨k, hk⟩
  obtain ⟨p, hp⟩ := (restriction L e τ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨hf.toFinset, ?_⟩
  intro d hd
  refine ⟨fun y => p.comp (slice L e τ d y), ?_⟩
  intro s
  apply LinearMap.ext
  intro f
  let w := (induced L e τ R).ρ s d ((induced L e τ R).origin s f)
  have hw : p (restriction L e τ w) = w := DFunLike.congr_fun hp w
  change w = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  simp only [← map_smul p]
  rw [← hw, ← map_sum p]
  apply congrArg p
  funext k
  let x := (point L).symm (k.val * d)
  have hx : parHeight L e x ∈ hf.toFinset := hf.mem_toFinset.mpr
    ⟨x, ⟨k.val * d, ⟨k.val, k.property, d, hd, rfl⟩, rfl⟩, rfl⟩
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem _ hx]
  · change w.val k.val = phase (parHeight L e x) s • (slice L e τ d (parHeight L e x) f) k
    have hs : (slice L e τ d (parHeight L e x) f) k = fiber L τ x (f.val x) := by
      simp only [slice, LinearMap.pi_apply, x, ite_true, LinearMap.comp_apply,
        LinearMap.proj_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
    rw [hs]
    exact twisted_eval L e τ R hR s d f k.val k.property
  · intro y _ hy
    have hxy : parHeight L e ((point L).symm (k.val * d)) ≠ y := Ne.symm hy
    simp only [Pi.smul_apply, slice, LinearMap.pi_apply, ite_eq_right hxy,
      LinearMap.zero_apply, smul_zero]

/-! ## Ambient twists -/

variable {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
  (g : Weighted.HeightImage X.α ≃+ Γ) (pull : RealTorus Γ →+ RealTorus Λ)

omit [Module ℝ E] [Module ℝ B] in
private theorem projected (x : G₀) :
    projectLinear L e g (parHeight L e x) = g ((twistedHeight X.α).height x) := by
  obtain ⟨m, a, k, hk, rfl⟩ := decompose L x
  rw [parHeight_eq L e _ _ _ hk, twistedHeight_mul, twistedHeight_mul, twistedHeight_radical,
    height_compact L k hk, add_zero, add_zero]
  change g (leviHeightLinear L.L (e.symm (e _))) = _
  rw [AddEquiv.symm_apply_apply, leviHeightLinear_point]

private theorem ambient_action (hR : SameRestriction L e τ R)
    (hd : DualProjection (projectLinear L e g) pull) (s : RealTorus Λ) (t : RealTorus Γ) :
    (induced L e τ R).ρ (s + pull t) =
      Langlands.twist (heightCharacter (basedAmbient L g).linear t) ((induced L e τ R).ρ s) := by
  apply MonoidHom.ext
  intro d
  apply LinearMap.ext
  intro f
  apply extK
  intro k hk
  have hm : ((heightCharacter (basedAmbient L g).linear t d) : ℂ) =
      phase (g ((twistedHeight X.α).height d)) t := by
    change phase (g ((twistedHeight X.α).linear (Additive.ofMul d))) t = _
    simp only [HeightChart.height, twistedHeight, zero_add]
  change _ = (((heightCharacter (basedAmbient L g).linear t d : ℂ) •
    ((induced L e τ R).ρ s d f))).val k
  rw [Submodule.coe_smul, Pi.smul_apply, hm, ← hR (s + pull t) _ k hk,
    ← hR s ((induced L e τ R).ρ s d f) k hk, (action_laws L e τ R).1,
    (action_laws L e τ R).1, picture_eval L e τ R hR, picture_eval L e τ R hR,
    phase_add, hd, projected, twistedHeight_mul, height_compact L k hk, zero_add,
    smul_smul, mul_comm]

private theorem ambient_origin (hR : SameRestriction L e τ R)
    (hd : DualProjection (projectLinear L e g) pull) (s : RealTorus Λ) (t : RealTorus Γ) :
    (induced L e τ R).origin (s + pull t) =
      phase (basedAmbient L g).origin t • (induced L e τ R).origin s := by
  apply LinearMap.ext
  intro f
  apply extK
  intro k hk
  let x := (point L).symm k
  have he : k = point L x := ((point L).apply_symm_apply k).symm
  have hx : g ((twistedHeight X.α).height x) = (basedAmbient L g).origin := by
    have hh := height_compact L k hk
    rw [he] at hh
    change (twistedHeight X.α).height (L.L.z * rationalPoints.map X.α.hom x) = 0 at hh
    rw [twistedHeight_mul, twistedHeight_auto] at hh
    have hx' : (twistedHeight X.α).height x = -(twistedHeight X.α).height L.L.z :=
      eq_neg_of_add_eq_zero_right hh
    rw [hx', map_neg]
    change _ = _ + g 0
    rw [map_zero, add_zero]
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, ← hR (s + pull t) _ k hk,
    ← hR s ((induced L e τ R).origin s f) k hk, he, origin_eval, origin_eval,
    picture_eval L e τ R hR, picture_eval L e τ R hR, map_smul, map_smul,
    phase_add, hd, projected, hx, smul_smul, mul_comm]

end CompactInduction

open CompactInduction in
/-- The common compact realization of twisted induction on rational points. -/
theorem twistedInduction : TwistedInductionStatement.{u,v,w} := by
  intro F _ _ _ _ _ X M L E _ _ Λ e τ _ _
  refine ⟨picture_unique L e τ, ?_⟩
  intro R hR
  refine ⟨induced_unique L e τ R, ?_⟩
  intro P hP
  rw [(induced_unique L e τ R).unique hP (action_laws L e τ R)]
  refine ⟨origin_bijective L e τ R, twisted_covariance L e τ R, compact_action L e τ R hR,
    polynomial L e τ R hR, ?_⟩
  intro B _ _ Γ g pull _ hd s t
  exact ⟨ambient_action L e τ R g pull hR hd s t, ambient_origin L e τ R g pull hR hd s t⟩

end Langlands.Stabilization.Local.WeightedPadic
