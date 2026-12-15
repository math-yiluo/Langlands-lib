import Langlands.Global.HermitianFrameUnimodular
import Langlands.Global.HermitianLeviComparison
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! # Finite frame covolume by a short lattice vector -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "H" => adelicFrameUnitary σ a
open LeftCosetSpace

variable [IsSimpleRing B]
local notation "T" => adelicUnitaryAction σ a
variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

variable (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
local notation "j" => frameUnitaryDiagonal σ a
local notation "D" => frameUnitaryDomain σ a
local notation "Λ" => frameLattice B

/-- The rational levels visible in both projections of a set of frames. -/
def frameCompactLevels (C : Set Z) : Set (rationalLevels σ) :=
  {t | realLevel σ t ∈ realFrameValue σ a '' (Prod.fst '' C) ∧
    finiteLevel σ t ∈ finiteFrameValue σ a '' (Prod.snd '' C)}

omit [IsSimpleRing B] in
theorem finite_frameCompactLevels {C : Set Z} (hc : IsCompact C) :
    (frameCompactLevels σ a C).Finite := by
  have hr := (hc.image continuous_fst).image (realFrameValue_smooth σ a).continuous
  have hf := (hc.image continuous_snd).image (continuous_finiteFrameValue σ a)
  exact (finite_rational_levels hr hf).preimage
    (Subtype.val_injective (p := fun t : B => t ∈ rationalLevels σ)).injOn

include b ha in
theorem exists_compact_frame_hits :
    ∃ C : Set Z, IsCompact C ∧ ∀ g : H, ∃ γ : Λ, γ ≠ 0 ∧ T g γ ∈ C := by
  have htop : 1 < frameHaar b univ := by
    rw [measure_univ_of_isAddLeftInvariant]
    exact ENNReal.one_lt_top
  have : Regular (frameHaar b) := by
    let K : TopologicalSpace.PositiveCompacts Z := Classical.arbitrary _
    exact regular_of_isAddLeftInvariant K.isCompact K.interior_nonempty K.isCompact.measure_lt_top.ne
  obtain ⟨C,_,hC,hc⟩ := isOpen_univ.exists_lt_isCompact htop
  refine ⟨_,(hC.prod hC).image (continuous_fst.sub continuous_snd),?_⟩
  intro g
  have hm : MeasurePreserving (T g) (frameHaar b) (frameHaar b) :=
    measurePreserving_splitFrameAction b σ a (realUnitaryAction σ a g) (finiteUnitaryAction σ a g)
      (adelicUnitaryAction_isometry σ a g).1 (adelicUnitaryAction_isometry σ a g).2 ha
  have hlt : frameHaar b (frameDomain b) < frameHaar b (T g ⁻¹' C) := by
    rw [frameHaar_frameDomain,hm.measure_preimage hC.measurableSet.nullMeasurableSet]
    exact hc
  obtain ⟨x,y,hxy,hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (isAddFundamentalDomain_frameDomain b) (hm.measurable hC.measurableSet).nullMeasurableSet hlt
  obtain ⟨_,⟨v,hv,rfl⟩,w,hw,hvw⟩ := Set.not_disjoint_iff.mp hnd
  refine ⟨x-y,sub_ne_zero.mpr hxy,?_⟩
  simp_rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm _ w, ← sub_eq_sub_iff_add_eq_add,
    ← AddSubgroup.coe_sub] at hvw
  rw [← hvw]
  refine ⟨(T g w,T g v),⟨hw,hv⟩,?_⟩
  exact Prod.ext (map_sub (realUnitaryAction σ a g) w.1 v.1).symm
    (map_sub (finiteUnitaryAction σ a g) w.2 v.2).symm

variable (μ : Measure (adelicFrameUnitary σ a)) [μ.IsHaarMeasure]
local notation "M" => frameOrbitMeasure σ a ha hdiv j D μ T

include ha hdiv in
theorem frameUnitaryDomain_le_orbits (C : Set Z) (hC : MeasurableSet C)
    (hc : ∀ g : H, ∃ γ : Λ, γ ≠ 0 ∧ T g γ ∈ C) : μ D ≤ ∑' t, M t C := by
  let : Countable B := (finBasis ℚ B).equivFun.injective.countable
  let E := fun γ : {γ : Λ // γ ≠ 0} => {y : H | T y γ.val ∈ C}
  have he : (⋃ γ, E γ) = univ := by
    apply eq_univ_of_forall
    intro g
    obtain ⟨γ,hγ,hg⟩ := hc g
    exact mem_iUnion.mpr ⟨⟨γ,hγ⟩,hg⟩
  have hb := measure_iUnion_le (μ := μ.restrict D) E
  rw [he,Measure.restrict_apply_univ] at hb
  refine hb.trans_eq ?_
  rw [← (rationalFrameFiberEquiv σ a).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun t => ?_
  let v := (frameRepresentative σ a t).val
  let f := fun y => T y (frameDiagonal v)
  have hf : Measurable f := (continuous_adelicUnitaryAction σ a _).measurable
  let r := fun x => j (frameTransport σ a ha hdiv t x)
  have hd := isDiscrete_frameUnitaryDiagonal σ a
  have hs : MeasurableSet D := measurableSet_fundamentalDomain _ hd
  have ht : ∀ x, ∃! γ : (j).range, (γ : H) * x ∈ D := fundamentalDomain_unique _ hd
  have hr := RankinSelbergGlobal.Unfolding.pairwise_disjoint_smul ht r (fun x => ⟨_,rfl⟩)
    (existsUnique_frameTransport_map σ a ha hdiv t j (frameUnitaryDiagonal_injective σ a))
  change _ = (μ.restrict (⋃ x, r x • D)).map f C
  rw [Measure.map_apply hf hC, Measure.restrict_apply (hf hC), inter_iUnion,
    measure_iUnion (fun x y hxy => (hr hxy).mono inter_subset_right inter_subset_right)
      (fun x => (hf hC).inter (hs.const_smul (r x)))]
  refine tsum_congr fun x => ?_
  rw [← measure_preimage_mul μ (r x), Measure.restrict_apply' hs]
  apply congrArg μ
  ext y
  change (T y (frameDiagonal x.val) ∈ C ∧ y ∈ D) ↔
    (T (j (frameTransport σ a ha hdiv t x) * y) (frameDiagonal (frameRepresentative σ a t).val) ∈ C ∧
      r x * y ∈ r x • D)
  rw [adelicUnitaryAction_mul, adelicUnitaryAction_diagonal, frameTransport_inv,
    mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel_left]

include h ha hσ hdiv

theorem IsNormalizedFrameFamily.finite_domain_mass
    (hf : ∀ t, HasFiniteFrameStabilizerVolume σ a t) :
    HasFiniteDomainMass (j).range μ (μ D) := by
  classical
  have := h.frame_rightInvariant σ a c b ha hσ hdiv (hf 0) (hf a) μ
  have hd := isDiscrete_frameUnitaryDiagonal σ a
  refine ⟨?_,D,isFundamentalDomain _ hd μ,rfl⟩
  obtain ⟨C,hC,hc⟩ := exists_compact_frame_hits σ a b ha
  apply ne_top_of_le_ne_top _ (frameUnitaryDomain_le_orbits σ a ha hdiv μ C hC.measurableSet hc)
  have hM (t) : ∃ m : ℝ, M t = ENNReal.ofReal m • ξ t := by
    obtain ⟨m,hm⟩ := h.exists_orbitMass σ a t c b ha hσ hdiv μ (hf t)
    have hp := hasFrameOrbitProduct_of_rectangle σ a ha hdiv j μ b c hσ dx dw dy ν h
      (realUnitaryAction σ a) (finiteUnitaryAction σ a) (adelicUnitaryAction_isometry σ a)
      (continuous_adelicUnitaryAction σ a) (adelicUnitaryAction_mul σ a)
      (adelicUnitaryAction_diagonal σ a) t m hm
    exact ⟨m,(hp.measure σ a ha hdiv j D (frameUnitaryDiagonal_injective σ a)
      (measurableSet_fundamentalDomain _ hd) (fundamentalDomain_unique _ hd) μ T t _ m).2⟩
  choose m hm using hM
  simp only [hm, Measure.smul_apply, smul_eq_mul]
  rw [tsum_eq_sum (s := (finite_frameCompactLevels σ a hC).toFinset)]
  · refine ENNReal.sum_ne_top.mpr fun t _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have := h.finite_fiber b σ a dx dw dy ν c ha hσ hdiv t
    exact hC.measure_lt_top.ne
  intro t ht
  suffices ξ t C = 0 by rw [this,mul_zero]
  by_contra hn
  have hr : ∀ᵐ z ∂ξ t, realFrameValue σ a z.1 = realLevel σ t :=
    quasiMeasurePreserving_fst.ae ((ae_frameMeasure σ a dx dw dy t).mono fun _ hz => hz.1)
  have hF : ∀ᵐ z ∂ξ t, finiteFrameValue σ a z.2 = finiteLevel σ t :=
    quasiMeasurePreserving_snd.ae (h.ae_level σ a c b t)
  obtain ⟨z,hz,h1,h2⟩ := exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae (hr.and hF))
  apply ht
  rw [Set.Finite.mem_toFinset]
  exact ⟨⟨z.1,⟨z,hz,rfl⟩,h1⟩,⟨z.2,⟨z,hz,rfl⟩,h2⟩⟩

/-- The comparison with the two prescribed masses needs only finite stabilizer volumes. -/
theorem IsNormalizedFrameFamily.distinguished_masses_of_stabilizers
    (hf : ∀ t, HasFiniteFrameStabilizerVolume σ a t) {m₀ m₁ : ℝ}
    (h₀ : HasFrameOrbitRectangle σ a j μ T 0 (ξ 0) m₀)
    (h₁ : HasFrameOrbitRectangle σ a j μ T a (ξ a) m₁) :
    m₀ = (μ D).toReal ∧ m₁ = (μ D).toReal :=
  h.distinguished_masses_division b σ a dx dw dy ν c ha hσ hdiv μ
    (h.finite_domain_mass σ a c b ha hσ hdiv μ hf) (fun t _ _ => hf t) h₀ h₁

end Langlands.Global.WeilSiegel
