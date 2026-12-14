import Langlands.Global.FiniteAdeleGenericSection
import Langlands.Global.HermitianMiddleProjection
import Langlands.Global.SimilitudeSecondKindCenter

/-! # Generic sections of a finite Hermitian plane -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel

section
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (s : AlgebraInvolution R D)
    {r : ℕ} (T : D →ₗ[R] (Fin r → R))

/-- The polar pairing of a hyperbolic plane in linear coordinates. -/
def planeLinear : D →ₗ[R] D →ₗ[R] (Fin r → R) where
  toFun y :=
    { toFun := fun z => T (s y * z + s z * y)
      map_add' := by intros; simp only [s.apply_add,mul_add,add_mul,map_add]; abel
      map_smul' := by intros; simp [← smul_add] }
  map_add' := by
    intros; ext; simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,
      s.apply_add,mul_add,add_mul,map_add,Pi.add_apply]; abel
  map_smul' := by
    intros; ext; simp [← smul_add]

private theorem skew_inv (t : Dˣ) (ht : s (t : D) = -(t : D)) :
    s (↑t⁻¹ : D) = -(↑t⁻¹ : D) := by
  have hu : s.units t = -t := Units.ext ht
  rw [← s.units_val, s.units_inv,hu]
  simp

private theorem planeLinear_skew (t : Dˣ) (ht : s (t : D) = -(t : D))
    (hc : ∀ z, Commute z (t : D)) (z : D) (hz : s z = z) :
    planeLinear s T t z = 0 ∧ planeLinear s T 1 (-(↑t⁻¹ : D) * z) = 0 ∧
      planeLinear s T t (-(↑t⁻¹ : D) * z) = T (z + z) := by
  have he : s (-(↑t⁻¹ : D) * z) = (↑t⁻¹ : D) * z := by
    rw [s.apply_mul,hz, map_neg,skew_inv s t ht,neg_neg,(hc z).units_inv_right.eq]
  change T (s t * z + s z * t) = 0 ∧
    T (s 1 * (-(↑t⁻¹ : D) * z) + s (-(↑t⁻¹ : D) * z) * 1) = 0 ∧
    T (s t * (-(↑t⁻¹ : D) * z) + s (-(↑t⁻¹ : D) * z) * t) = _
  rw [he,ht,hz,(hc z).eq,s.apply_one,one_mul,mul_one,mul_assoc (↑t⁻¹ : D),
    (hc z).eq,← mul_assoc,← mul_assoc (↑t⁻¹ : D)]
  simp
end

variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Y" => (Fin r → Af)

theorem exists_skew_baseChange_unit (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (R : Type) [CommRing R] [Algebra ℚ R] :
    ∃ t : (R ⊗[ℚ] B)ˣ, σ.baseChange R t = -(t : R ⊗[ℚ] B) ∧
      ∀ z, Commute z (t : R ⊗[ℚ] B) := by
  obtain ⟨z,hz,hne⟩ := hσ
  let w := σ z - z
  have hw : w ∈ Subring.center B := (Subring.center B).sub_mem (σ.apply_mem_center hz) hz
  have hsw : σ w = -w := by unfold w; rw [map_sub,σ.apply_apply,neg_sub]
  obtain ⟨u,hu⟩ := (hdiv w (sub_ne_zero.mpr hne)).map
    (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] R ⊗[ℚ] B)
  refine ⟨u,?_,?_⟩
  · rw [hu]
    change σ.baseChange R (1 ⊗ₜ[ℚ] w) = -(1 ⊗ₜ[ℚ] w)
    rw [AlgebraInvolution.baseChange_tmul, hsw, TensorProduct.tmul_neg]
  · rw [hu]
    intro x
    change Commute x (1 ⊗ₜ[ℚ] w)
    refine TensorProduct.inductionOn x ?_ (fun _ _ hx hy => hx.add_left hy)
    · intro r b
      unfold Commute SemiconjBy
      rw [Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        one_mul,mul_one,(Subring.mem_center_iff.mp hw) b]

variable [Module.Finite ℚ B] [IsSimpleRing B]
local notation "A" => ℝ ⊗[ℚ] B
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
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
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

local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology

/-- The linear contribution of the last coordinate to the level tuple. -/
def finitePlaneLinear : Bf →ₗ[Af] Bf →ₗ[Af] Y :=
  planeLinear (σ.baseChange Af) (traceLevelLinear σ c Af)

omit [IsSimpleRing B] [Module.Finite ℚ B] in
theorem finitePlaneLinear_apply (y z : Bf) : finitePlaneLinear σ c y z =
    traceLevelLinear σ c Af (σ.baseChange Af y * z + σ.baseChange Af z * y) := rfl

set_option maxHeartbeats 600000 in
theorem ae_finitePlaneLinear_section (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure Bf) [μ.IsAddHaarMeasure] :
    ∀ᵐ y ∂μ, ∃ S : Y →ₗ[Af] Bf, ∀ v, finitePlaneLinear σ c y (S v) = v := by
  obtain ⟨t,ht,hc⟩ := exists_skew_baseChange_unit σ hσ hdiv Af
  let k := algebraMap ℚ Af (1/2)
  let p := k • traceLevelLift σ c Af
  let q := (LinearMap.mul Af Bf (-(↑t⁻¹ : Bf))).comp p
  have hp (v : Y) : σ.baseChange Af (p v) = p v := by
    rw [show p v = k • traceLevelLift σ c Af v from rfl,AlgebraInvolution.apply_smul,
      traceLevelLift_symmetric]
  have he (v : Y) : traceLevelLinear σ c Af (p v + p v) = v := by
    have hk : k + k = 1 := by unfold k; rw [← map_add]; norm_num
    change traceLevelLinear σ c Af (k • traceLevelLift σ c Af v + k • traceLevelLift σ c Af v) = _
    rw [← add_smul,hk,one_smul,traceLevelLinear_lift]
  have hs (v : Y) := planeLinear_skew (σ.baseChange Af) (traceLevelLinear σ c Af)
    t ht hc (p v) (hp v)
  apply FiniteAdeles.ae_exists_section μ (finitePlaneLinear σ c) 1 (t : Bf) p q
  · intro v
    rw [finitePlaneLinear_apply, AlgebraInvolution.apply_one, hp, one_mul,mul_one,he]
  · exact fun v => (hs v).2.2.trans (he v)
  · exact fun v => (hs v).1
  · exact fun v => (hs v).2.1

variable {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

/-- Almost everywhere on every normalized finite fiber the last coordinate
can be used to vary all trace coordinates independently. -/
theorem IsNormalizedFrameFamily.ae_plane_section
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (i : rationalLevels σ) :
    ∀ᵐ x ∂ν i, ∃ S : Y →ₗ[Af] Bf, Continuous S ∧
      ∀ v, finitePlaneLinear σ c x.2.1 (S v) = v := by
  let μ : Measure Bf := addHaar
  have : μ.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Bf)).IsAddHaarMeasure
  have hac := h.absolutelyContinuous_middle σ a c b ha hσ hdiv i μ
  have hm : Measurable (finiteFrameMiddle (B := B)) := measurable_fst.comp measurable_snd
  have he := (ae_finitePlaneLinear_section σ c hσ hdiv μ).filter_mono hac.ae_le
  filter_upwards [ae_of_ae_map hm.aemeasurable he] with x hx
  obtain ⟨S,hS⟩ := hx
  exact ⟨S,IsModuleTopology.continuous_of_linearMap S,hS⟩

end Langlands.Global.WeilSiegel
