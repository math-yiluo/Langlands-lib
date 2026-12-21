import Langlands.Global.HermitianPlaneNullParameters
import Langlands.Global.HermitianExtendedVolume
import Langlands.Global.HermitianRadicalReduction

/-! # Finite covolume of the isotropic plane stabilizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField Set Topology MeasureTheory
open scoped TensorProduct Classical
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic LeftCosetSpace

variable {ι D : Type} [Ring D] [Algebra ℚ D] [Fintype ι]
    (θ : AlgebraInvolution ℚ D) (c : ι → D) (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
local notation "K" => adelicPlaneStabilizer θ c 0
local notation "M" => adelicDiagonalIsometries θ c
local notation "Γ" => planeDiagonal θ c 0
local notation "t₀" => (2:ℚ)⁻¹

section Over
variable (S : Type) [CommRing S] [Algebra ℚ S]
local notation "E" => S ⊗[ℚ] D
local notation "cS" => (fun i => (1:S) ⊗ₜ[ℚ] c i)
local notation "σ" => θ.baseChange S
local notation "bS" => ((1:S) ⊗ₜ[ℚ] (0:D))
local notation "tS" => algebraMap ℚ S t₀
local notation "K₀" => extendedPlaneStabilizer θ c 0 S
local notation "f₀" => ((0,0,1) : planeSpaceOver ι D S)

private theorem half_add : tS + tS = 1 := by rw [← map_add,show t₀+t₀=1 by norm_num,map_one]

omit [Fintype ι] in
include hc in
private theorem fixOver (i : ι) : σ (cS i) = cS i := by
  rw [AlgebraInvolution.baseChange_tmul,hc]
omit [Fintype ι] in
include hu in
private theorem unitsOver (i : ι) : IsUnit (cS i) :=
  (hu i).map (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] E)

local notation "hbS" => TensorProduct.tmul_zero (R := ℚ) (1:S) (N := D)
local notation "hcS" => fixOver θ c hc S
local notation "huS" => unitsOver c hu S

/-- Shears of the extended vector stabilizer in unrestricted coordinates. -/
def planeNullOver (hc : ∀ i, θ (c i) = c i) (p : ι → E) (q : E) : K₀ :=
  planeNullParam σ cS bS tS hbS (fixOver θ c hc S) (half_add S) p q

/-- The projection over a scalar algebra. -/
def planeNullProjectionOver (hu : ∀ i, IsUnit (c i)) : K₀ →* diagonalIsometriesOver θ c S :=
  planeNullProjection σ cS bS (unitsOver c hu S) hbS

/-- The section over a scalar algebra. -/
def planeNullSectionOver : diagonalIsometriesOver θ c S →* K₀ := planeNullSection σ cS bS

local notation "nS" => planeNullOver θ c S hc
local notation "πS" => planeNullProjectionOver θ c S hu
local notation "jS" => planeNullSectionOver θ c S

theorem planeNullProjectionOver_section (g : diagonalIsometriesOver θ c S) : πS (jS g) = g :=
  planeNullProjection_section σ cS bS huS hbS g

theorem planeNullProjectionOver_shear (p : ι → E) (q : E) : πS (nS p q) = 1 :=
  planeNullProjection_param σ cS bS hbS hcS tS (half_add S) huS p q

theorem planeNullOver_first (p : ι → E) (q : E) (g : K₀) :
    ((nS p q * g).val.val f₀).1 = (g.val.val f₀).1 + p :=
  planeNullParam_first σ cS bS hbS hcS tS (half_add S) p q g

theorem planeNullOver_central (g : K₀) (hg : πS g = 1) (z : E) :
    nS 0 z * g = nS (g.val.val f₀).1 ((g.val.val f₀).2.1 + z) :=
  planeNullParam_central σ cS bS hbS hcS tS (half_add S) huS g hg z

theorem isPlaneExtension_nullSection (g : pairingIsometries ℚ (diagonalPair θ c)) :
    IsPlaneExtension (planeNullSection θ c 0 g) (jS (extendDiagonalIsometry θ c S g)) := by
  intro s x
  exact Prod.ext (extendDiagonalIsometry_tmul θ c S g s x.1) rfl

theorem isPlaneExtension_nullParam (p : ι → D) (q : D) :
    IsPlaneExtension (planeNullParam θ c 0 t₀ rfl hc (by norm_num) p q)
      (nS (fun i => (1:S) ⊗ₜ[ℚ] p i) ((1:S) ⊗ₜ[ℚ] q)) := by
  intro s x
  have he : planeNullEntry σ cS tS (fun i => (1:S) ⊗ₜ[ℚ] p i) ((1:S) ⊗ₜ[ℚ] q) =
      (1:S) ⊗ₜ[ℚ] planeNullEntry θ c t₀ p q := by
    rw [planeNullEntry,planeNullEntry,AlgebraInvolution.baseChange_tmul,diagonalPair_tmul,one_mul,
      TensorProduct.tmul_smul,IsScalarTower.algebraMap_smul,TensorProduct.tmul_sub,TensorProduct.tmul_sub]
  rw [planeNullOver,planeNullParam_apply,planeNullParam_apply,he]
  simp only [extendedFrameTensor,diagonalPair_tmul,Algebra.TensorProduct.tmul_mul_tmul,
    one_mul,TensorProduct.tmul_add,TensorProduct.tmul_sub,Pi.add_apply,Pi.add_def]

variable [Module.Finite ℚ D] [TopologicalSpace S] [IsTopologicalRing S]
private local instance : TopologicalSpace E := moduleTopology S E
private local instance : IsModuleTopology S E := ⟨rfl⟩
private local instance : IsTopologicalRing E := IsModuleTopology.isTopologicalRing S E

theorem continuous_planeNullOver : Continuous fun x : (ι → E) × E => nS x.1 x.2 :=
  continuous_planeNullParam σ cS bS hbS hcS tS (half_add S)

theorem continuous_planeNullProjectionOver : Continuous (πS) :=
  continuous_planeNullProjection σ cS bS huS hbS

theorem continuous_planeNullSectionOver : Continuous (jS) :=
  continuous_planeNullSection σ cS bS
end Over

/-- The split quotient on adelic stabilizers at level zero. -/
def adelicPlaneNullProjection (hu : ∀ i, IsUnit (c i)) : K →* M :=
  (planeNullProjectionOver θ c ℝ hu).prodMap (planeNullProjectionOver θ c Af hu)

def adelicPlaneNullSection : M →* K :=
  (planeNullSectionOver θ c ℝ).prodMap (planeNullSectionOver θ c Af)

local notation "π₀" => adelicPlaneNullProjection θ c hu
local notation "j₀" => adelicPlaneNullSection θ c
local notation "N" => MonoidHom.ker (π₀)
local notation "n₁" => planeNullOver θ c ℝ hc
local notation "n₂" => planeNullOver θ c Af hc
local notation "f₁" => ((0,0,1) : planeSpaceOver ι D ℝ)
local notation "f₂" => ((0,0,1) : planeSpaceOver ι D Af)
local notation "X" => ((ι → A) × A)
local notation "Y" => ((ι → F) × F)

theorem adelicPlaneNullProjection_section (g : M) : π₀ (j₀ g) = g :=
  Prod.ext (planeNullProjectionOver_section θ c hu ℝ g.1) (planeNullProjectionOver_section θ c hu Af g.2)

theorem adelicPlaneNullSection_mem (g : M) (hg : g ∈ (diagonalIsometryDiagonal θ c).range) :
    j₀ g ∈ Γ := by
  obtain ⟨h,rfl⟩ := hg
  exact ⟨planeNullSection θ c 0 h,isPlaneExtension_nullSection θ c ℝ h,isPlaneExtension_nullSection θ c Af h⟩

/-- The two unrestricted parameter maps together, landing in the kernel. -/
def adelicPlaneNullParam (hc : ∀ i, θ (c i) = c i) (x : X × Y) : N :=
  ⟨(planeNullOver θ c ℝ hc x.1.1 x.1.2,planeNullOver θ c Af hc x.2.1 x.2.2),Prod.ext (planeNullProjectionOver_shear θ c hc hu ℝ _ _)
    (planeNullProjectionOver_shear θ c hc hu Af _ _)⟩

local notation "n₀" => adelicPlaneNullParam θ c hu hc

theorem adelicPlaneNullParam_mem (p : ι → D) (q : D) :
    (n₀ ((fun i => (1:ℝ) ⊗ₜ[ℚ] p i,(1:ℝ) ⊗ₜ[ℚ] q),
      (fun i => (1:Af) ⊗ₜ[ℚ] p i,(1:Af) ⊗ₜ[ℚ] q))).val ∈ Γ :=
  ⟨_,isPlaneExtension_nullParam θ c hc ℝ p q,isPlaneExtension_nullParam θ c hc Af p q⟩

variable [Module.Finite ℚ D]
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩

theorem continuous_adelicPlaneNullParam : Continuous (n₀) :=
  ((continuous_planeNullOver θ c hc ℝ).prodMap (continuous_planeNullOver θ c hc Af)).subtype_mk _

include hc in
/-- A compact set of representatives up to left multiplication by rational shears. -/
theorem compact_adelicPlaneNullKernel : ∃ C : Set N, IsCompact C ∧
    ∀ g : N, ∃ γ : N, γ.val ∈ Γ ∧ γ*g ∈ C := by
  obtain ⟨U,J,hU,hJ,hr⟩ := hasCompactAdditiveReduction (B := D)
  have h₁ := (isCompact_univ_pi fun _ : ι => hU).prod hU
  have h₂ := (isCompact_univ_pi fun _ : ι => hJ).prod hJ
  refine ⟨_,(h₁.prod h₂).image (continuous_adelicPlaneNullParam θ c hc hu),?_⟩
  intro g
  choose p hp hp' using fun i => hr ((g.val.1.val.val f₁).1 i) ((g.val.2.val.val f₂).1 i)
  let a := n₀ ((fun i => (1:ℝ) ⊗ₜ[ℚ] p i,0),(fun i => (1:Af) ⊗ₜ[ℚ] p i,0))
  have ha : a.val ∈ Γ := by
    simpa only [TensorProduct.tmul_zero] using adelicPlaneNullParam_mem θ c hc hu p 0
  let y := a*g
  obtain ⟨z,hz,hz'⟩ := hr (y.val.1.val.val f₁).2.1 (y.val.2.val.val f₂).2.1
  let d := n₀ ((0,(1:ℝ) ⊗ₜ[ℚ] z),(0,(1:Af) ⊗ₜ[ℚ] z))
  have hd : d.val ∈ Γ := by
    simpa only [d,Pi.zero_apply,TensorProduct.tmul_zero,Pi.zero_def] using
      adelicPlaneNullParam_mem θ c hc hu 0 z
  refine ⟨d*a,(Γ).mul_mem hd ha,(( (y.val.1.val.val f₁).1, (y.val.1.val.val f₁).2.1 + (1:ℝ) ⊗ₜ[ℚ] z),
    ((y.val.2.val.val f₂).1, (y.val.2.val.val f₂).2.1 + (1:Af) ⊗ₜ[ℚ] z)),
    ⟨⟨?_,hz⟩,⟨?_,hz'⟩⟩,?_⟩
  · intro i _
    change (((n₁ (fun k => (1:ℝ) ⊗ₜ[ℚ] p k) 0 * g.val.1).val.val f₁).1 i) ∈ U
    rw [planeNullOver_first]
    exact hp i
  · intro i _
    change (((n₂ (fun k => (1:Af) ⊗ₜ[ℚ] p k) 0 * g.val.2).val.val f₂).1 i) ∈ J
    rw [planeNullOver_first]
    exact hp' i
  · rw [mul_assoc]
    have hy : π₀ y.val = 1 := y.property
    exact Subtype.ext (Prod.ext
      (planeNullOver_central θ c hc hu ℝ y.val.1 (congrArg Prod.fst hy) ((1:ℝ) ⊗ₜ[ℚ] z)).symm
      (planeNullOver_central θ c hc hu Af y.val.2 (congrArg Prod.snd hy) ((1:Af) ⊗ₜ[ℚ] z)).symm)

private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
attribute [local instance] diagonalIsometriesOver_locallyCompact planeStabilizer_secondCountable
  planeStabilizer_locallyCompact

include hc hu in
/-- Finite covolume for the diagonal group gives finite covolume for the
isotropic stabilizer after adjoining the hyperbolic plane. -/
theorem hasFinitePlaneStabilizerVolume_zero
    (hf : HasFiniteHaarDomain (diagonalIsometryDiagonal θ c).range) :
    HasFinitePlaneStabilizerVolume θ c 0 := by
  let : IsTopologicalGroup (planeIsometriesOver θ c ℝ) := pairingIsometryTopologicalGroup ℝ _
  let : IsTopologicalGroup (planeIsometriesOver θ c Af) := pairingIsometryTopologicalGroup Af _
  have hp : Continuous (π₀) := (continuous_planeNullProjectionOver θ c hu ℝ).prodMap
    (continuous_planeNullProjectionOver θ c hu Af)
  have hj : Continuous (j₀) := (continuous_planeNullSectionOver θ c ℝ).prodMap
    (continuous_planeNullSectionOver θ c Af)
  let : SecondCountableTopology K := by infer_instance
  let : SecondCountableTopology N := IsEmbedding.subtypeVal.secondCountableTopology
  have hclosed : IsClosed (N : Set K) := isClosed_eq hp continuous_const
  let : LocallyCompactSpace N := hclosed.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := hf.quotient hf.1
  obtain ⟨C,hC,hr⟩ := compact_adelicPlaneNullKernel θ c hc hu
  have hd := isDiscrete_planeDiagonal θ c 0
  have := Semidirect.isFiniteMeasure_haarQuotientMeasure (i := (N).subtype) (j := j₀) (p := π₀)
    (adelicPlaneNullProjection_section θ c hu) (fun h hh => ⟨⟨h,hh⟩,rfl⟩)
    (fun n => n.property) IsEmbedding.subtypeVal hj hp (Γ) hd hC hr
    (diagonalIsometryDiagonal θ c).range hf.1 (adelicPlaneNullSection_mem θ c)
  exact (HasFiniteHaarDomain.of_quotient hd).2

end Langlands.Global.WeilSiegel
