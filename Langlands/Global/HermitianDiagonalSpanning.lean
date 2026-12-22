import Langlands.Global.HermitianDiagonalGram
import Langlands.Global.HermitianSpanningDifferences

/-! # Uniform compact bounds for a spanning family of rational vectors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Shimura Module NumberField Set Topology MeasureTheory MeasureTheory.Measure
open scoped TensorProduct Classical Pointwise
namespace Langlands.Global.WeilSiegel
open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D]
    (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "Af" => FiniteAdeles ℚ
local notation "A" => ℝ ⊗[ℚ] D
local notation "F" => Af ⊗[ℚ] D
local notation "V" => (ι → D)
local notation "Z" => adelicDiagonalSpace ι D
local notation "Y" => adelicPlaneSpace ι D
local notation "Λ" => planeVectorLattice ι D
local notation "G" => adelicDiagonalIsometries θ c

/-- Nonzero vectors of the plane lattice transformed by the diagonal isometry
on the first summand and the identity on both hyperbolic coordinates. -/
def movedPlaneLattice (g : G) : Set Y :=
  {z | ∃ γ : Λ, γ ≠ 0 ∧
    ((g.1.val γ.val.1.1, γ.val.1.2),g.2.val γ.val.2.1,γ.val.2.2) = z}

private theorem span_of_real_diagonalSpan (g : G) {S : Set (ι → D)}
    (h : Submodule.span ℝ ((fun x => (diagonalApply θ c g (diagonalVector x)).1) '' S) = ⊤) :
    Submodule.span ℚ S = ⊤ := by
  by_contra hne
  obtain ⟨f,hf,hker⟩ := (Submodule.span ℚ S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
  let e := (diagonalTensorEquiv (ι := ι) (D := D) ℝ).trans g.1.val
  let l := (f.baseChange ℝ).comp e.symm.toLinearMap
  have he (x : V) : l (diagonalApply θ c g (diagonalVector x)).1 = (1:ℝ) ⊗ₜ[ℚ] f x := by
    change f.baseChange ℝ (e.symm (e ((1:ℝ) ⊗ₜ[ℚ] x))) = _
    rw [LinearEquiv.symm_apply_apply,LinearMap.baseChange_tmul]
  have hh : ⊤ ≤ LinearMap.ker l := by
    rw [← h,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    have hz : f x = 0 := hker (Submodule.subset_span hx)
    rw [SetLike.mem_coe, LinearMap.mem_ker,he,hz,TensorProduct.tmul_zero]
  apply hf
  apply LinearMap.ext
  intro x
  have hz : l (diagonalApply θ c g (diagonalVector x)).1 = 0 := hh Submodule.mem_top
  rw [he] at hz
  exact Algebra.TensorProduct.includeRight_injective («A» := ℝ) (B := ℚ)
    (algebraMap ℚ ℝ).injective (hz.trans (TensorProduct.tmul_zero _ _).symm)

variable [Module.Finite ℚ D]
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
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
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace

private theorem packing_movedPlaneLattice (ha : IsAnisotropicDiagonal θ c) :
    ∃ W : Set Y, W ∈ 𝓝 0 ∧ ∀ (g : G), ∀ x ∈ W, ∀ y ∈ W, x - y ∉ movedPlaneLattice θ c g := by
  obtain ⟨K,_,hK,hpack⟩ := exists_diagonal_packing θ c ha
  let q : Y → Z := fun u => (u.1.1,u.2.1)
  let r : Y → Y := fun u => ((0,u.1.2),0,u.2.2)
  have hq : Continuous q := by unfold q; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hd : IsDiscrete (Λ : Set Y) :=
    SetLike.isDiscrete_iff_discreteTopology.mpr discrete_planeVectorLattice
  obtain ⟨O,hO,hOΛ⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd 0 (Λ).zero_mem
  have h0 : (0:Y) ∈ O := (show (0:Y) ∈ O ∩ (Λ : Set Y) by rw [hOΛ]; exact rfl).1
  have hn : (fun u : Y × Y => r (u.1-u.2)) ⁻¹' O ∈ 𝓝 ((0,0) : Y × Y) :=
    (hO.preimage (hr.comp (continuous_fst.sub continuous_snd))).mem_nhds
      (by change r (0-0) ∈ O; rw [sub_zero]; exact h0)
  obtain ⟨U,hU,B,hB,hu⟩ := mem_nhds_prod_iff.mp hn
  refine ⟨(q ⁻¹' K) ∩ (U ∩ B),Filter.inter_mem (hq.continuousAt.preimage_mem_nhds hK)
    (Filter.inter_mem hU hB),?_⟩
  rintro g x hx y hy ⟨γ,hγ,he⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := planeVectorLatticeEquiv.surjective γ
  have heq : diagonalApply θ c g (diagonalVector a) = q x - q y := congrArg q he
  have ha0 := hpack g a (q x) (q y) hx.1 hy.1 heq
  subst a
  apply hγ
  apply Subtype.ext
  have hro : r (x-y) ∈ O := hu (show (x,y) ∈ U ×ˢ B from ⟨hx.2.1,hy.2.2⟩)
  rw [← he] at hro
  have hh : planeVectorDiagonal ((0:V),b) ∈ O := by
    change r (planeVectorDiagonal ((0:V),b)) ∈ O at hro
    have hfix : r (planeVectorDiagonal ((0:V),b)) = planeVectorDiagonal ((0:V),b) := by
      simp [r,planeVectorDiagonal,extendedFrameTensor,Pi.zero_def]
    rwa [hfix] at hro
  have hm : planeVectorDiagonal ((0:V),b) ∈ O ∩ (Λ : Set Y) := ⟨hh,⟨_,rfl⟩⟩
  rw [hOΛ] at hm
  exact hm

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
include hc hu in
private theorem differences_movedPlaneLattice {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
    (g : G) : HasLargeSetDifferences (planeHaar e) (movedPlaneLattice θ c g) := by
  let k := adelicPlaneInclusion θ c 0 (adelicPlaneNullSection θ c g)
  let f := adelicPlaneAction θ c k⁻¹
  have hm : MeasurePreserving f (planeHaar e) (planeHaar e) :=
    measurePreserving_adelicPlaneAction e θ c hc hu k⁻¹
  intro C hC hvol
  have hlt : planeHaar e (planeDomain e) < planeHaar e (f ⁻¹' C) := by
    rw [planeHaar_planeDomain,hm.measure_preimage hC.measurableSet.nullMeasurableSet]
    exact hvol
  have : MeasurableAdd Y := ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
  obtain ⟨x,y,hxy,hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (isAddFundamentalDomain_planeDomain e) (hm.measurable hC.measurableSet).nullMeasurableSet hlt
  obtain ⟨_,⟨v,hv,rfl⟩,w,hw,hvw⟩ := Set.not_disjoint_iff.mp hnd
  refine ⟨f w,hw,f v,hv,x-y,sub_ne_zero.mpr hxy,?_⟩
  simp_rw [AddSubgroup.vadd_def,vadd_eq_add,add_comm _ w,← sub_eq_sub_iff_add_eq_add,
    ← AddSubgroup.coe_sub] at hvw
  change f (↑(x-y) : Y) = f w - f v
  rw [← hvw,map_sub]

include hc hu in
/-- There is a common compact set meeting every transformed rational lattice
in the images of a spanning set over the rationals. -/
theorem exists_compact_diagonal_span (ha : IsAnisotropicDiagonal θ c) :
    ∃ C : Set Z, IsCompact C ∧ ∀ g : G,
      Submodule.span ℚ {x : V | diagonalApply θ c g (diagonalVector x) ∈ C} = ⊤ := by
  obtain ⟨W,hw,hpack⟩ := packing_movedPlaneLattice θ c ha
  let e := finBasis ℚ (V × D × D)
  let p : Y →+ (ι → A) := (AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)
  let s : (ι → A) → Y := fun x => ((x,0,0),0)
  have hp : Continuous p := continuous_fst.fst
  have hs : Continuous s := by unfold s; fun_prop
  obtain ⟨C,hC,h⟩ := exists_compact_spanning_differences (planeHaar e) p hp s hs (fun _ => rfl) hw
  let q : Y → Z := fun u => (u.1.1,u.2.1)
  have hq : Continuous q := by unfold q; fun_prop
  refine ⟨q '' C,hC.image hq,?_⟩
  intro g
  apply span_of_real_diagonalSpan θ c g
  apply top_unique
  rw [← h _ (differences_movedPlaneLattice θ c hc hu e g) (hpack g)]
  apply Submodule.span_mono
  rintro _ ⟨z,⟨hz,γ,_,rfl⟩,rfl⟩
  obtain ⟨⟨a,b⟩,rfl⟩ := planeVectorLatticeEquiv.surjective γ
  exact ⟨a,⟨_,hz,rfl⟩,rfl⟩

end Langlands.Global.WeilSiegel
