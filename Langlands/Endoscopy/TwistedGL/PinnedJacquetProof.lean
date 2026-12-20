import Langlands.Endoscopy.TwistedGL.PinnedJacquetStatement
import Langlands.Endoscopy.TwistedGL.PinnedValueProof
import Langlands.Endoscopy.TwistedGL.TwistedSubgroupsProof

/-! # Pinned change of variables for the Jacquet integral -/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear HarmonicAnalysis NormalizedIntertwining Whittaker MeasureTheory
open GenericIntertwining GenericIntertwining.BlockModels

universe u v z

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

namespace JacquetTransport

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
  [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
  (hcont : Continuous c) {n : ℕ} (D : BlockShape n)

local instance : SecondCountableTopology F.Carrier := F.canonicalTopologicalData.secondCountableTopology

local notation "T" => F.canonicalTopologicalData

/-- The reversal is fixed by the action on block permutations. -/
theorem twist_long : glTwist c n hc (long F D.reverse) = long F D := by
  have hr : thetaWeyl (Fin.revPerm (n := D.length)) = Fin.revPerm := by
    ext i
    simp only [thetaWeyl_apply, Fin.revPerm_apply, Fin.rev_rev]
  have h := glTwist_weylRepresentative_reverse F c hc D Fin.revPerm
  erw [hr] at h
  exact h

variable (π' π : Blocks.{u,v} F.canonicalTopologicalData D)
  (e : BlockEquivalences F.canonicalTopologicalData D π' π)

local notation "δ" => thetaBlocks F c hc hcont D π

/-- Pull back sections in the model used for the Jacquet functional. The extra
parameter equality allows evaluation on an independently written affine line. -/
def pull (s r : Fin D.length → ℂ) (hr : thetaParameter s = r)
    (f : (standard F D).sections (leviAction F D π' s)) :
    (standard F D.reverse).sections (leviAction F D.reverse δ r) := by
  subst r
  exact source F D.reverse δ (thetaParameter s)
    ((pinnedChoice F c hc hcont D π s).equiv.toLinearEquiv
      (induceBlocks T D π' π e s ((source F D π' s).symm f)))

theorem pull_source (s : Fin D.length → ℂ) (f : induced T D π' s) :
    pull F c hc hcont D π' π e s (thetaParameter s) rfl (source F D π' s f) =
      source F D.reverse δ (thetaParameter s)
        ((pinnedChoice F c hc hcont D π s).equiv.toLinearEquiv (induceBlocks T D π' π e s f)) := by
  change source F D.reverse δ (thetaParameter s)
    ((pinnedChoice F c hc hcont D π s).equiv.toLinearEquiv
      (induceBlocks T D π' π e s ((source F D π' s).symm (source F D π' s f)))) = _
  rw [Representation.Equiv.symm_apply_apply]

theorem pull_eval (s r : Fin D.length → ℂ) (hr : thetaParameter s = r)
    (f : (standard F D).sections (leviAction F D π' s)) (g : GeneralLinear n F.Carrier) :
    (standard F D.reverse).eval (leviAction F D.reverse δ r)
        (pull F c hc hcont D π' π e s r hr f) g =
      thetaTensor F c hc hcont D π (PiTensorProduct.map (fun i => (e i).toLinearMap)
        ((standard F D).eval (leviAction F D π' s) f (glTwist c n hc g))) := by
  subst r
  obtain ⟨x, hx⟩ := (source F D π' s).toLinearEquiv.surjective f
  change source F D π' s x = f at hx
  subst f
  erw [pull_source, source_eval, PinnedPullback.eval, source_eval]
  rfl

/-- On the maximal compact the pullback acts by a fixed tensor map and a change of point. -/
theorem pull_flat (s r : ℂ → Fin D.length → ℂ) (hr : ∀ z, thetaParameter (s z) = r z)
    (f : ∀ z, (standard F D).sections (leviAction F D π' (s z)))
    (hf : Flat (standard F D) (maximalCompact T n) (fun z => leviAction F D π' (s z)) f) :
    Flat (standard F D.reverse) (maximalCompact T n) (fun z => leviAction F D.reverse δ (r z))
      (fun z => pull F c hc hcont D π' π e (s z) (r z) (hr z) (f z)) := by
  intro z k hk
  have H := hf z _ (glTwist_mem_maximalCompact F c hc hcont hk)
  exact (pull_eval F c hc hcont D π' π e (s z) (r z) (hr z) (f z) k).trans
    ((congrArg (fun x => thetaTensor F c hc hcont D π
        (PiTensorProduct.map (fun i => (e i).toLinearMap) x)) H).trans
      (pull_eval F c hc hcont D π' π e (s 0) (r 0) (hr 0) (f 0) k).symm)

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear n F.Carrier)] [BorelSpace (GeneralLinear n F.Carrier)]
  (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]

private def restrictEquiv {G : Type*} [Group G] [TopologicalSpace G]
    (φ : G ≃ₜ* G) (U V : Subgroup G) (h : U.map φ.toMulEquiv.toMonoidHom = V) : U ≃ₜ* V where
  toFun x := ⟨φ x.val, h ▸ Subgroup.mem_map_of_mem φ.toMulEquiv.toMonoidHom x.property⟩
  invFun y := ⟨φ.symm y.val, by
    have hy : y.val ∈ U.map φ.toMulEquiv.toMonoidHom := by
      rw [h]
      exact y.property
    obtain ⟨x, hx, he⟩ := hy
    change φ x = y.val at he
    rw [← he, φ.symm_apply_apply]
    exact hx⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul φ x.val y.val)
  continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The twist is its own inverse between the two Jacquet domains. -/
def cellEquiv : (jacquetCell F D.reverse μ).domain ≃ₜ* (jacquetCell F D μ).domain :=
  (restrictEquiv (glTwistContinuous c n hc hcont) (D.reverse.unipotentSubgroup F.Carrier)
    (D.reverse.reverse.unipotentSubgroup F.Carrier)
    (glTwist_map_unipotentSubgroup c hc D.reverse)).symm

/-- The number of scalar slots in the Jacquet domain is invariant under reversal. -/
theorem cell_mass :
    (jacquetCell F D μ).μ {u | u.val ∈ maximalCompact T n} =
      μ ((T).Integers : Set F.Carrier) ^ D.radicalEntryDimension := by
  have hO : IsOpen ((T).Integers : Set F.Carrier) :=
    (LocalFieldData.ofInstances F.Carrier).isOpen_integers
  have hK : IsOpen (maximalCompact T n : Set (GeneralLinear n F.Carrier)) :=
    BaseChange.TwistedVanDijk.isOpen_integralGL n
  have hu : (D.reverse.unipotentSubgroup F.Carrier).map (MulAut.conj 1).toMonoidHom =
      D.reverse.unipotentSubgroup F.Carrier := by
    ext g
    simp [Subgroup.mem_map]
  have h := D.reverse.conjugatedRadicalMeasure_integralSubgroup F.Carrier 1 _ hu
    (T).Integers hO.measurableSet hK (maximalCompact T n).one_mem μ 1
  have hd : D.reverse.radicalEntryDimension = D.radicalEntryDimension :=
    D.radicalEntryDimension_permute Fin.revPerm
  rw [one_mul, hd] at h
  exact h

/-- The common scalar entry measure gives equality, with no Haar scalar remaining. -/
theorem measurePreserving :
    MeasurePreserving (cellEquiv F c hc hcont D μ).toHomeomorph.toMeasurableEquiv
      (jacquetCell F D.reverse μ).μ (jacquetCell F D μ).μ := by
  let := (T).generalLinearSecondCountableTopology n
  let e := cellEquiv F c hc hcont D μ
  let C := jacquetCell F D μ
  let C' := jacquetCell F D.reverse μ
  have hclosed : IsClosed (C.domain : Set (GeneralLinear n F.Carrier)) :=
    D.reverse.isClosed_unipotentSubgroup F.Carrier
  let : SecondCountableTopology C.domain := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace C.domain := hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : C.μ.IsHaarMeasure := C.haar
  let : C'.μ.IsHaarMeasure := C'.haar
  let : (C'.μ.map e).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map C'.μ e
  let S : Set C.domain := {u | u.val ∈ maximalCompact T n}
  have hK : IsOpen (maximalCompact T n : Set (GeneralLinear n F.Carrier)) :=
    BaseChange.TwistedVanDijk.isOpen_integralGL n
  have hKc : IsCompact (maximalCompact T n : Set (GeneralLinear n F.Carrier)) :=
    BaseChange.TwistedVanDijk.isCompact_integralGL n
  have hS : IsOpen S := hK.preimage continuous_subtype_val
  have hSc : IsCompact S := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hKc
  let A : TopologicalSpace.PositiveCompacts C.domain :=
    ⟨⟨S, hSc⟩, by
      change (interior S).Nonempty
      rw [hS.interior_eq]
      exact ⟨1, (maximalCompact T n).one_mem⟩⟩
  have he : Measurable e := e.continuous.measurable
  have hpre : e ⁻¹' S = {u | u.val ∈ maximalCompact T n} := by
    ext u
    change glTwist c n hc u.val ∈ maximalCompact T n ↔ u.val ∈ maximalCompact T n
    refine ⟨fun h => ?_, glTwist_mem_maximalCompact F c hc hcont⟩
    simpa only [glTwist_glTwist] using glTwist_mem_maximalCompact F c hc hcont h
  have hm : C'.μ.map e A = C.μ A := by
    change C'.μ.map e S = C.μ S
    rw [Measure.map_apply he hS.measurableSet, hpre]
    exact (cell_mass F D.reverse μ).trans ((congrArg (fun m : ℕ =>
      μ ((T).Integers : Set F.Carrier) ^ m) (D.radicalEntryDimension_permute Fin.revPerm)).trans
      (cell_mass F D μ).symm)
  refine ⟨he, ?_⟩
  change C'.μ.map e = C.μ
  rw [Measure.haarMeasure_unique (C'.μ.map e) A, hm, ← Measure.haarMeasure_unique C.μ A]

variable (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : ∀ x, ψ (c x) = ψ x)
  (ω' : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData D π'))
  (ωθ : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData D.reverse
    (thetaBlocks F c hc hcont D π)))
  (hω : ∀ x, ωθ (thetaTensor F c hc hcont D π
      (PiTensorProduct.map (fun i => (e i).toLinearMap) x)) = ω' x)

local notation "χ" => entrywiseCharacter ψ.complex n

include hψ hω in
/-- Pointwise comparison including the inverse character and the signed lift. -/
theorem integrand_eq (s r : Fin D.length → ℂ) (hr : thetaParameter s = r)
    (f : (standard F D).sections (leviAction F D π' s)) (u : (jacquetCell F D.reverse μ).domain) :
    (jacquetCell F D.reverse μ).integrand χ (standard F D.reverse)
      (leviAction F D.reverse δ r) ωθ (pull F c hc hcont D π' π e s r hr f) u =
    (jacquetCell F D μ).integrand χ (standard F D) (leviAction F D π' s) ω' f
      (cellEquiv F c hc hcont D μ u) := by
  let y := Subgroup.inclusion (jacquetCell F D.reverse μ).le u
  have hχ : χ (upperTwist c hc n y) = χ y :=
    entrywiseCharacter_upperTwist c hc ψ.complex (fun x => congrArg Subtype.val (hψ x)) y
  unfold JacquetCell.integrand
  erw [pull_eval, hω, map_mul, map_inv]
  change ω' ((standard F D).eval (leviAction F D π' s) f
      ((glTwist c n hc (long F D.reverse))⁻¹ * glTwist c n hc u.val)) * (χ y : ℂ)⁻¹ =
    ω' ((standard F D).eval (leviAction F D π' s) f
      ((long F D)⁻¹ * glTwist c n hc u.val)) * (χ (upperTwist c hc n y) : ℂ)⁻¹
  rw [twist_long, hχ]

include hψ hω in
theorem integral_eq (s r : Fin D.length → ℂ) (hr : thetaParameter s = r)
    (f : (standard F D).sections (leviAction F D π' s)) :
    (∫ u, (jacquetCell F D.reverse μ).integrand χ (standard F D.reverse)
      (leviAction F D.reverse δ r) ωθ (pull F c hc hcont D π' π e s r hr f) u
      ∂(jacquetCell F D.reverse μ).μ) =
    ∫ y, (jacquetCell F D μ).integrand χ (standard F D) (leviAction F D π' s) ω' f y
      ∂(jacquetCell F D μ).μ := by
  refine Eq.trans ?_ ((measurePreserving F c hc hcont D μ).integral_comp'
    ((jacquetCell F D μ).integrand χ (standard F D) (leviAction F D π' s) ω' f))
  exact integral_congr_ae (Filter.Eventually.of_forall
    (integrand_eq F c hc hcont D π' π e μ ψ hψ ω' ωθ hω s r hr f))

open BlockLine Filter

theorem theta_line {m : ℕ} (s d : Fin m → ℂ) (z : ℂ) :
    thetaParameter (s + parameter d z) = thetaParameter s + parameter (thetaParameter d) z := by
  ext i
  simp only [thetaParameter, Pi.add_apply, parameter, neg_mul, neg_add]

variable (Ω' : ∀ s, functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
    ((standard F D).ind (leviAction F D π' s)))
  (Ωθ : ∀ r, functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n)
    ((standard F D.reverse).ind (leviAction F D.reverse (thetaBlocks F c hc hcont D π) r)))

omit [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear n F.Carrier)] [BorelSpace (GeneralLinear n F.Carrier)] in
theorem eval_congr (s r : Fin D.length → ℂ) (hr : thetaParameter s = r)
    (f : (standard F D).sections (leviAction F D π' s)) :
    (Ωθ (thetaParameter s)).val (pull F c hc hcont D π' π e s (thetaParameter s) rfl f) =
      (Ωθ r).val (pull F c hc hcont D π' π e s r hr f) := by
  subst r
  rfl

include hψ hω in
set_option maxHeartbeats 1500000 in
/-- Compare flat lifts along a decreasing line through an arbitrary base point. -/
theorem compare (h' : JacquetFamily F D π' ψ μ ω' Ω')
    (hθ : JacquetFamily F D.reverse δ ψ μ ωθ Ωθ) (s : Fin D.length → ℂ) :
    ∀ f : (standard F D).sections (leviAction F D π' s),
      (Ωθ (thetaParameter s)).val (pull F c hc hcont D π' π e s (thetaParameter s) rfl f) =
        (Ω' s).val f := by
  let d : Fin D.length → ℂ := fun i => -(i.val : ℂ)
  have hd : StrictAnti (fun i => (d i).re) := by
    intro i j hij
    simp only [d, Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff]
    exact_mod_cast (show i.val < j.val from hij)
  have hdθ : StrictAnti (fun i => (thetaParameter d i).re) := by
    intro i j hij
    simp only [thetaParameter, Complex.neg_re, neg_lt_neg_iff]
    exact hd (Fin.rev_lt_rev.mpr hij)
  obtain ⟨A, ha, hA⟩ := h'.continues s d hd
  obtain ⟨B, hb, hB⟩ := hθ.continues (thetaParameter s) (thetaParameter d) hdθ
  obtain ⟨t, ht, ht'⟩ := (hA.and hB).exists
  have hzero : ∀ f₀ : (standard F D).sections (leviAction F D π' (s + parameter d 0)),
      (Ωθ (thetaParameter (s + parameter d 0))).val
        (pull F c hc hcont D π' π e (s + parameter d 0) _ rfl f₀) =
          (Ω' (s + parameter d 0)).val f₀ := by
    intro f₀
    obtain ⟨f, hf, rfl⟩ := ha.lifts f₀
    let g := fun z : ℂ => pull F c hc hcont D π' π e (s + parameter d z)
      (thetaParameter s + parameter (thetaParameter d) z) (theta_line s d z) (f z)
    have hg := pull_flat F c hc hcont D π' π e (fun z => s + parameter d z)
      (fun z => thetaParameter s + parameter (thetaParameter d) z) (theta_line s d) f hf
    refine (eval_congr F c hc hcont D π' π e ψ Ωθ _ _ (theta_line s d 0) (f 0)).trans ?_
    refine (hb.analytic g hg).eqOn_of_preconnected_of_eventuallyEq
      (ha.analytic f hf) hb.connected (hb.region ht') ?_ hb.zero
    filter_upwards [ha.openRegion.mem_nhds ht, hb.openRegion.mem_nhds ht'] with z hz hz'
    exact (hb.integral z hz' (g z)).2.symm.trans
      ((integral_eq F c hc hcont D π' π e μ ψ hψ ω' ωθ hω _ _ (theta_line s d z) (f z)).trans
        (ha.integral z hz (f z)).2)
  have h0 : s + parameter d 0 = s := by
    ext i
    simp [parameter]
  rwa [h0] at hzero

end JacquetTransport

set_option maxHeartbeats 1500000 in
/-- AGIKMS §3.2, pinned compatibility of continued Jacquet functionals. -/
theorem pinnedJacquet : PinnedJacquetStatement.{u,v,z} := by
  intro p _ F K _ _ c hc hcont n D T _ _ _ _ ψ μ _ π' π e δ U χ hψ ω' ωθ hω Ω' Ωθ h' hθ t P f
  have h := JacquetTransport.compare F c hc hcont D π' π e μ ψ hψ ω' ωθ hω Ω' Ωθ h' hθ t
    (source F D π' t f)
  rw [JacquetTransport.pull_source,
    pinnedPullback_eq F c hc hcont (pinnedChoice F c hc hcont D π t) P] at h
  exact h

end Langlands.Endoscopy.TwistedGL
