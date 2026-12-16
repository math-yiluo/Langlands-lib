import Langlands.Global.HermitianRectangleRatio

/-! # A common stabilizer at the coefficient levels -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

section Local
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D)
    (t a : D)

/-- An isometry fixing the first basis vector still preserves the pairing
when the coefficient of that vector is changed. -/
theorem mem_frameUnitary_of_fix_first (ht : IsUnit t) (g : frameUnitary σ t)
    (hg : g.val (1,0,0) = (1,0,0)) : g.val ∈ frameUnitary σ a := by
  have h (x : D × D × D) : (g.val x).1 = x.1 := by
    have he := g.property (1,0,0) x
    rw [hg] at he
    apply ht.mul_left_cancel
    simpa [framePair] using he
  intro x y
  have he := g.property x y
  simp only [framePair,h] at he ⊢
  exact congrArg (_ + ·) (add_left_cancel he)

end Local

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
local notation "H" => adelicFrameUnitary σ a
open LeftCosetSpace
variable (t : rationalLevels σ) [IsSimpleRing B]
local notation "G" => adelicFrameUnitary σ t
local notation "K" => adelicFrameStabilizer σ t t
local notation "T" => adelicUnitaryAction σ a
local notation "j" => frameUnitaryDiagonal σ t
local notation "ι" => frameUnitaryDiagonal σ a
local notation "Γ" => Subgroup.comap (Subgroup.subtype K) (MonoidHom.range j)
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "t₁" => (1 : ℝ) ⊗ₜ[ℚ] (t:B)
local notation "t₂" => (1 : Af) ⊗ₜ[ℚ] (t:B)
local notation "a₁" => (1 : ℝ) ⊗ₜ[ℚ] (a:B)
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)

omit [Module.Finite ℚ B] [IsSimpleRing B] in
private theorem first_diagonal : frameDiagonal (B := B) (1,0,0) = ((1,0,0),(1,0,0)) := by
  simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩

theorem mem_frameStabilizer_coeff (x : H) :
    x ∈ adelicFrameStabilizer σ a a ↔
      x.1.val (1,0,0) = (1,0,0) ∧ x.2.val (1,0,0) = (1,0,0) := by
  rw [← Subgroup.inv_mem_iff]
  change T x⁻¹ (frameDiagonal (frameRepresentative σ a a).val) =
    frameDiagonal (frameRepresentative σ a a).val ↔ _
  rw [frameRepresentative_coeff,first_diagonal]
  exact Prod.ext_iff

variable (ht : IsUnit (t:B))

/-- Keep the two underlying linear equivalences of a plane isometry,
changing only the coefficient on the fixed line. -/
def framePlaneInclusion : K →* H where
  toFun g := (⟨g.val.1.val,mem_frameUnitary_of_fix_first S t₁ a₁
    (ht.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)) g.val.1
      ((mem_frameStabilizer_coeff σ t g.val).mp g.property).1⟩,
    ⟨g.val.2.val,mem_frameUnitary_of_fix_first W t₂ a₂
      (ht.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)) g.val.2
      ((mem_frameStabilizer_coeff σ t g.val).mp g.property).2⟩)
  map_one' := rfl
  map_mul' _ _ := rfl

local notation "p" => framePlaneInclusion σ a t ht

theorem framePlaneInclusion_injective : Function.Injective p := by
  intro x y he
  exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) he))
    (Subtype.ext (congrArg (fun z => z.2.val) he)))

theorem continuous_framePlaneInclusion : Continuous p := by
  let : TopologicalSpace (Module.End ℝ X) := moduleTopology ℝ _
  let : TopologicalSpace (Module.End Af Xf) := moduleTopology Af _
  apply Continuous.prodMk
  · apply (isEmbedding_frameUnitaryGL S a₁).continuous_iff.mpr
    exact (isEmbedding_frameUnitaryGL S t₁).continuous.comp continuous_subtype_val.fst
  · apply (isEmbedding_frameUnitaryGL W a₂).continuous_iff.mpr
    exact (isEmbedding_frameUnitaryGL W t₂).continuous.comp continuous_subtype_val.snd

theorem framePlaneInclusion_mem (x : K) : p x ∈ adelicFrameStabilizer σ a a :=
  (mem_frameStabilizer_coeff σ a _).mpr ((mem_frameStabilizer_coeff σ t _).mp x.property)

theorem framePlaneInclusion_range (ha : IsUnit (a:B)) (y : H) :
    y ∈ (p).range ↔ frameOrbitProjection σ a T a y =
      frameDiagonal (frameRepresentative σ a a).val := by
  change y ∈ (p).range ↔ y ∈ adelicFrameStabilizer σ a a
  constructor
  · rintro ⟨u,rfl⟩
    exact framePlaneInclusion_mem σ a t ht u
  · intro hy
    exact ⟨⟨_,framePlaneInclusion_mem σ t a ha ⟨y,hy⟩⟩,rfl⟩

private theorem rational_fix_first (u : frameUnitary σ (a:B))
    (hu : ι u ∈ adelicFrameStabilizer σ a a) : u.val (1,0,0) = (1,0,0) := by
  apply frameDiagonal_injective
  have he : frameDiagonal (u.val (1,0,0)) =
      ((ι u).1.val (frameDiagonal (B := B) (1,0,0)).1,
        (ι u).2.val (frameDiagonal (B := B) (1,0,0)).2) :=
    Prod.ext (extendFrameUnitary_extension σ a ℝ u _).symm
      (extendFrameUnitary_extension σ a Af u _).symm
  rw [he,first_diagonal]
  exact Prod.ext_iff.mpr ((mem_frameStabilizer_coeff σ a _).mp hu)

/-- The subgroup obtained by pulling back rational points is independent of
the new coefficient. -/
theorem framePlaneInclusion_comap (ha : IsUnit (a:B)) :
    (ι).range.comap p = Γ := by
  ext x
  constructor
  · rintro ⟨u,hu⟩
    have hfix := rational_fix_first σ a u (hu.symm ▸ framePlaneInclusion_mem σ a t ht x)
    refine ⟨⟨u.val,mem_frameUnitary_of_fix_first σ (a:B) (t:B) ha u hfix⟩,?_⟩
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) hu))
      (Subtype.ext (congrArg (fun z => z.2.val) hu))
  · rintro ⟨u,hu⟩
    have hfix := rational_fix_first σ t u (by rw [hu]; exact x.property)
    refine ⟨⟨u.val,mem_frameUnitary_of_fix_first σ (t:B) (a:B) ht u hfix⟩,?_⟩
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) hu))
      (Subtype.ext (congrArg (fun z => z.2.val) hu))

private local instance : SecondCountableTopology K :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace K :=
  (isClosed_adelicFrameStabilizer σ t t).locallyCompactSpace

include ht in
/-- A common choice of measure and positive finite rational covolume for the
plane stabilizer, independent of the coefficient in the target group. -/
theorem exists_framePlane_mass (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) :
    ∃ (κ : Measure K) (v : ℝ≥0∞), κ.IsHaarMeasure ∧ HasFiniteDomainMass Γ κ v ∧ v ≠ 0 := by
  have := countable_of_isDiscrete Γ (isDiscrete_rationalFrameStabilizer σ t t)
  obtain ⟨κ,v,hκ,hv⟩ := hasFiniteFrameStabilizerVolume σ t ht hσ hdiv t
  refine ⟨κ,v,hκ,hv,?_⟩
  obtain ⟨_,D,hD,rfl⟩ := hv
  exact hD.measure_ne_zero (NeZero.ne κ)

variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
local notation "D" => frameUnitaryDomain σ a

/-- Compare the ambient mass with the common plane covolume at the
coefficient level. The fixed source coefficient is `t`. -/
theorem IsNormalizedFrameFamily.plane_rectangle_ratio
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a:B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure H) [μ.IsHaarMeasure] {κ : Measure K} [κ.IsHaarMeasure]
    {v : ℝ≥0∞} (hv : HasFiniteDomainMass Γ κ v)
    {R : Set H} {E : Set K} {O : Set Z}
    (q : IsOrbitRectangle p (frameOrbitProjection σ a T a) R E O)
    (hR : MeasurableSet R) (hO : MeasurableSet O) (hR₀ : μ R ≠ 0) (hR₁ : μ R ≠ ∞)
    (hp₀ : κ E * ξ a O ≠ 0) (hp₁ : κ E * ξ a O ≠ ∞) :
    μ R * v = μ D * (κ E * ξ a O) := by
  have hd := isDiscrete_rationalFrameStabilizer σ t t
  have hr := hv.rightInvariant Γ hd κ
  obtain ⟨hf,F,hF,rfl⟩ := hv
  exact h.rectangle_ratio σ a c b ha hσ hdiv μ (Or.inr rfl) (k := p)
    ⟨(continuous_framePlaneInclusion σ a t ht).measurable, framePlaneInclusion_injective σ a t ht,
      framePlaneInclusion_range σ a t ht ha, inferInstance, hr, inferInstance,
      by rw [framePlaneInclusion_comap σ a t ht ha]; exact countable_of_isDiscrete Γ hd,
      by rw [framePlaneInclusion_comap σ a t ht ha]; exact hF, hf,
      q,hR,hO,hR₀,hR₁,hp₀,hp₁⟩

end Langlands.Global.WeilSiegel
