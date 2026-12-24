import Langlands.Global.HermitianPlanePositive

/-! # A common finite rectangle for two weighted plane charts -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 380000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module MeasureTheory Topology Set NumberField
open scoped TensorProduct ENNReal
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
local notation "Af" => FiniteAdeles ℚ
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
variable {R : Type} [Ring R] [Algebra ℚ R] [Module.Finite ℚ R]
local notation "A" => ℝ ⊗[ℚ] R
local notation "F" => Af ⊗[ℚ] R
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := R) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := R) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := R) Af).isClosedEmbedding.locallyCompactSpace
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : MeasurableSpace Fˣ := borel _
private local instance : BorelSpace Fˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : SecondCountableTopology Fˣ := by
  let : SecondCountableTopology Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Fˣ := by
  let : LocallyCompactSpace Fᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup planeStabilizer_secondCountable planeStabilizer_locallyCompact
  planeIsometriesOver_locallyCompact
open Langlands.Shimura.AlgebraInvolution RationalLattice
variable {ι D : Type} [Fintype ι] [DecidableEq ι] [DivisionRing D] [Algebra ℚ D] [Module.Finite ℚ D]
    {θ : AlgebraInvolution ℚ D} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ τ' : AlgebraInvolution ℚ B} {a a' : rationalLevels σ}
    {e f f' : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D} {d d' : Option ι → D} {k : Option ι → Dˣ}
    {Γ : Subring B} {Λ : Subring D}
local notation "Df" => Af ⊗[ℚ] D
local notation "Lf" => frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))
local notation "Lf'" => frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a':B))

/-- A pair of scalar and matrix levels suitable for comparing two integral
parameters by transport on a single compact open plane subgroup. -/
structure IsPlaneComparisonLevel (θ : AlgebraInvolution ℚ D) (c : ι → D) (v : ι → Df)
    (Λ : Subring D) (b b' : D) (N M : ℕ) (J : AddSubgroup (Option ι → Option ι → Df)) : Prop where
  level : IsPlaneCongruenceLevel (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i) v
    (finiteAdelicOrder Λ) N J
  scalar_ne : N ≠ 0
  matrix_ne : M ≠ 0
  even : 4 ∣ N
  matching : HasPlaneLevelMatch θ Λ N b b'

variable {ρ : Measure (frameLineGroup (σ.baseChange (FiniteAdeles ℚ)) ((1:FiniteAdeles ℚ) ⊗ₜ[ℚ] (a:B)))}
    {ρ' : Measure (frameLineGroup (σ.baseChange (FiniteAdeles ℚ)) ((1:FiniteAdeles ℚ) ⊗ₜ[ℚ] (a':B)))}

theorem MatchedFrameLineLevels.exists_planeComparisonLevel
    (hm : MatchedFrameLineLevels σ a a' Γ ρ ρ') (hΓ : σ.IsStableOrder Γ)
    (e : B ≃ₐ[ℚ] Matrix (Option ι) (Option ι) D) (k : Option ι → Dˣ)
    (hθ : θ.IsSecondKind) (hΛ : θ.IsStableOrder Λ) (c : ι → D) (hc : ∀ j, c j ∈ Λ)
    (v : ι → Df) (hv : ∀ j, ((1:Af) ⊗ₜ[ℚ] c j) * v j = 1)
    (b b' : D) (hb : IsUnit b) (hb' : IsUnit b') (hs : θ b = b) (hs' : θ b' = b') :
    ∃ N M : ℕ, IsPlaneComparisonLevel θ c v Λ b b' N M (planeGramLattice e k Γ M) ∧
      ρ (frameLineLevel σ a Γ M) = ρ' (frameLineLevel σ a' Γ M) := by
  obtain ⟨l,m,hl,hmo,hB⟩ := exists_planeGramLattice_bounds e k hΓ hΛ
  obtain ⟨L,hL,hA⟩ := exists_planeLevelMatch hθ hΛ hb.unit hb'.unit hs hs'
  obtain ⟨M,hM,⟨s,h⟩,he⟩ := hm (l*(m*L)) (mul_pos (Nat.pos_of_ne_zero hl) (mul_pos hmo hL))
  let N := m*L*s
  have hN : M = N*l := by rw [h]; unfold N; ring
  have hn : N ≠ 0 := fun h0 => hM (by rw [hN,h0,zero_mul])
  obtain ⟨h4,ha⟩ := hA N hn ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
  obtain ⟨hu,hd⟩ := hB N ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  refine ⟨N,M,⟨?_,hn,hM,h4,ha⟩,he⟩
  rw [hN]
  exact ⟨fun hx => involution_mem_frameOrder hΛ hx,fun j => planeOrder_mem (hc j),hv,hu,hd⟩

omit [Module.Finite ℚ D] in
private theorem fixed_parameter (θ : AlgebraInvolution ℚ D) (i : rationalLevels θ) :
    θ (planeParameter θ i) = planeParameter θ i := by
  have hi : θ (i:D) = (i:D) := sub_eq_zero.mp i.property
  rw [planeParameter,θ.apply_smul,map_neg,hi]

omit [Module.Finite ℚ D] in
private theorem unit_parameter (θ : AlgebraInvolution ℚ D) (i : rationalLevels θ) {x : D}
    (hx : IsUnit x) (h : planeParameter θ i + θ (planeParameter θ i) = x) :
    IsUnit (planeParameter θ i) := by
  apply isUnit_iff_ne_zero.mpr
  intro he
  rw [he,map_zero,zero_add] at h
  exact hx.ne_zero h.symm

variable [Nontrivial B] [Nonempty ι]
    (ht : IsFrameAdjoint σ (a:B) τ) (ht' : IsFrameAdjoint σ (a':B) τ')
    (h : IsDiagonalChart τ θ f d) (h' : IsDiagonalChart τ' θ f' d')
    (i i' : rationalLevels θ) {n : ℕ} (β : Basis (Fin n) ℝ σ.realSkew)
    {η : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a))}
    {η' : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a'))}
    [η.IsHaarMeasure] [η'.IsHaarMeasure] [ρ.IsHaarMeasure] [ρ'.IsHaarMeasure]
local notation "b" => (planeParameter θ i)
local notation "b'" => (planeParameter θ i')
local notation "c" => (d ∘ some)
local notation "Ar" => ℝ ⊗[ℚ] D
local notation "G" => planeIsometriesOver θ c ℝ
local notation "Gf" => planeIsometriesOver θ c Af
private local instance : T2Space G := pairingIsometryT2 ℝ _
private local instance : T2Space Gf := pairingIsometryT2 Af _
private local instance : IsTopologicalGroup G := pairingIsometryTopologicalGroup ℝ _
private local instance : IsTopologicalGroup Gf := pairingIsometryTopologicalGroup Af _

/-- Plane masses agree for integral shared diagonal entries and integral
parameters, with a common skew basis and cofinal matching line levels. -/
theorem IsWeightedGramChart.planeMass_eq (hw : IsWeightedGramChart e k (a:B) f d)
    (hw' : IsWeightedGramChart e k (a':B) f' d') (hd : ∀ j, d' (some j) = d (some j))
    (hb : b + θ b = d none) (hb' : b' + θ b' = d' none)
    (hθ : θ.IsSecondKind) (hc : ∀ j, θ (d (some j)) = d (some j))
    (hΛ : θ.IsStableOrder Λ) (hint : ∀ j, d (some j) ∈ Λ) (hi : b ∈ Λ) (hi' : b' ∈ Λ)
    (hΓ : σ.IsStableOrder Γ) (hη : ht.HasLineBallNormalization a β η)
    (hη' : ht'.HasLineBallNormalization a' β η') (hm : MatchedFrameLineLevels σ a a' Γ ρ ρ') :
    ht.planeMass a h b hb η ρ = ht'.planeMass a' h' b' hb' η' ρ' := by
  obtain ⟨y,rfl⟩ : ∃ y : D, d' = fun j => j.elim y (c) := by
    refine ⟨d' none,funext fun j => ?_⟩
    cases j with
    | none => rfl
    | some j => exact hd j
  have hu (j : ι) : IsUnit (c j) := h.units (some j)
  let v (j : ι) := (1:Af) ⊗ₜ[ℚ] (↑(hu j).unit⁻¹:D)
  let u (j : ι) := (1:ℝ) ⊗ₜ[ℚ] (↑(hu j).unit⁻¹:D)
  have hv (j) : ((1:Af) ⊗ₜ[ℚ] c j) * v j = 1 := by
    rw [show c j = ((hu j).unit:D) from rfl]; unfold v
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,Units.mul_inv,Algebra.TensorProduct.one_def]
  have hur (j) : ((1:ℝ) ⊗ₜ[ℚ] c j) * u j = 1 := by
    rw [show c j = ((hu j).unit:D) from rfl]; unfold u
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,Units.mul_inv,Algebra.TensorProduct.one_def]
  obtain ⟨N,M,H,he⟩ := hm.exists_planeComparisonLevel hΓ e k hθ hΛ (c) hint v hv b b'
    (unit_parameter θ i (h.units none) hb) (unit_parameter θ i' (h'.units none) hb')
    (fixed_parameter θ i) (fixed_parameter θ i')
  have hc' := (compact_open_planeOrder hΛ).1
  obtain ⟨hk,ho⟩ := adelicFrameOrder_compact_open hΛ H.scalar_ne
  have hj := (compact_open_planeGramLattice e k hΓ H.matrix_ne).2
  have hv' (j) := (hu j).map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] Df)
  have hop := H.level.isOpen_subgroup hv' hc' ho hj
  have hcp := H.level.isCompact_subgroup hv' hc' ho hj hk
  let α := finBasis ℚ ((ι → D) × D × D)
  let γ := finBasis ℚ (rationalLevels θ)
  let dx : Measure (ι → Ar) := Measure.addHaar
  let dw : Measure θ.realSkew := Measure.addHaar
  have : dx.IsAddHaarMeasure := by unfold dx; infer_instance
  have : dw.IsAddHaarMeasure := by unfold dw; infer_instance
  obtain ⟨dy,hdy,ν,hν⟩ := exists_normalizedPlaneFamily α θ (c) γ hc dx dw hu hθ
    (fun _ => isUnit_iff_ne_zero.mpr)
  let μ : Measure G := Measure.haar
  let μf : Measure Gf := Measure.haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have : μf.IsHaarMeasure := by unfold μf; infer_instance
  have h₁ := hw.congruenceTubeMass ht h b hb η ρ β α γ hc hθ i rfl μ μf H.level u hur hν hη hΓ hi hop hcp
  have h₂ := hw'.congruenceTubeMass ht' h' b' hb' η' ρ' β α γ hc hθ i' rfl μ μf H.level u hur hν hη' hΓ hi' hop hcp
  have he' := hν.orbit_mass_eq_of_match α θ (c) γ hc hu hΛ H.scalar_ne H.even H.level i i'
    hi hi' H.matching (H.level.isCompact_orbit hcp _).measurableSet
  have : (dx.prod (dw.prod dy)).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact h₁.eq h₂ (congrArg₂ (· * ·) he he')

end Langlands.Global.WeilSiegel
