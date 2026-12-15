import Langlands.Global.HermitianWignerPermutations
import Langlands.Global.HermitianMassComparison

/-! # Uniform bounds on families of Hermitian Wigner tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
section Parameter
variable {Y : Type*} (C : Set Y)

/-- The parameter topology with one block `C` and all other points isolated. -/
@[instance_reducible] def blockTopology : TopologicalSpace Y where
  IsOpen U := ∀ x ∈ C, x ∈ U → C ⊆ U
  isOpen_univ := fun _ _ _ => subset_univ _
  isOpen_inter _ _ h h' := fun x hx hu => subset_inter (h x hx hu.1) (h' x hx hu.2)
  isOpen_sUnion s hs := by
    intro x hx hu
    obtain ⟨U,hU,hxU⟩ := mem_sUnion.mp hu
    exact (hs U hU x hx hxU).trans (subset_sUnion_of_mem hU)


theorem blockTopology_open : @IsOpen Y (blockTopology C) C := fun _ _ _ => Subset.rfl

theorem blockTopology_singleton {x : Y} (hx : x ∉ C) : @IsOpen Y (blockTopology C) ({x} : Set Y) := by
  let := blockTopology C
  intro y hy he
  exact (hx ((mem_singleton_iff.mp he) ▸ hy)).elim

theorem blockTopology_compact : @IsCompact Y (blockTopology C) C := by
  let := blockTopology C
  rcases C.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h]; exact @isCompact_empty Y (blockTopology ∅)
  apply isCompact_of_finite_subcover
  intro ι U ho hU
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hx)
  exact ⟨{i},fun y hy => mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,ho i x hx hi hy⟩⟩

theorem blockTopology_locallyCompact : @LocallyCompactSpace Y (blockTopology C) := by
  let := blockTopology C
  constructor
  intro x n hn
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hn
  by_cases h : x ∈ C
  · exact ⟨C,(blockTopology_open C).mem_nhds h,(ho x h hx).trans hU,blockTopology_compact C⟩
  exact ⟨{x},(blockTopology_singleton C h).mem_nhds rfl,singleton_subset_iff.mpr (hU hx),isCompact_singleton⟩

end Parameter

variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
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

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "P" => adelicFramePairing σ a
local notation "F" => phaseFourier (frameHaar b) P
local notation "μ₀" => frameHaar b

local notation "W" => FrameWignerSpace b σ a
local notation "G" => Equiv.Perm W
local notation "H" => Equiv.Perm (Z × Z)
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : (frameHaar b).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (frameHaar b).IsNegInvariant :=
  IsAddHaarMeasure.isNegInvariant_of_regular _

/-- A common linear growth bound on real phase coordinates and a common
compact image bound on the finite phase coordinates. -/
def HasFramePhaseBounds (S : Set H) : Prop :=
  (∃ C : ℝ, 1 ≤ C ∧ ∀ M ∈ S, ∀ p : Z × Z,
    ‖((M p).1.1,(M p).2.1)‖ ≤ C * ‖(p.1.1,p.2.1)‖) ∧
  ∀ K : Set (Xf × Xf), IsCompact K → ∃ K' : Set (Xf × Xf), IsCompact K' ∧
    ∀ M ∈ S, ∀ p : Z × Z, (p.1.2,p.2.2) ∈ K → ((M p).1.2,(M p).2.2) ∈ K'

/-- Test permutations covered by a given family of phase permutations. -/
def frameWignerBlock (S : Set H) : Set G :=
  {g | ∃ M ∈ S, FrameWignerCovariant b σ a g M}

abbrev FramePhasePerm := H
variable {S : Set (FramePhasePerm (B := B))}
local notation "C₀" => frameWignerBlock b σ a S

theorem HasFramePhaseBounds.wigner (h : HasFramePhaseBounds S) (f : W) :
    HasWignerDecay μ₀ P (fun g : C₀ => (g.val f).val) := by
  choose M hM hcov using (show ∀ g : C₀, ∃ M ∈ S, FrameWignerCovariant b σ a g.val M from
    fun g => g.property)
  obtain ⟨C,hC,hb⟩ := h.1
  refine f.property.2.2.transport (fun _ => ()) _ (fun g x y => ((M g)⁻¹ (x,y)).1)
    (fun g x y => ((M g)⁻¹ (x,y)).2) ?_ ?_ C hC ?_
  · intro g x y
    simpa using (hcov g f ((M g)⁻¹ (x,y))).le
  · intro K hK
    obtain ⟨K',hK',hs⟩ := h.2 K hK
    refine ⟨K',hK',fun g x y hxy => ?_⟩
    simpa using hs (M g) (hM g) ((M g)⁻¹ (x,y)) hxy
  intro g x y
  simpa using hb (M g) (hM g) ((M g)⁻¹ (x,y))

variable [IsSimpleRing B] (ha : IsUnit (a : B))
private local instance : ContinuousSMul Af Bf := IsModuleTopology.toContinuousSMul Af Bf

include ha in
theorem frameTestDecay_of_wigner {ι : Type*} (f : ι → W)
    (h : HasWignerDecay μ₀ P (fun i => (f i).val)) : HasTestDecay (fun i => (f i).val) := by
  let r := fun x : Xf => algebraMap ℚ Af (2 : ℚ)⁻¹ • x
  have hh (x : Xf) : r (x + x) = x := by
    rw [← two_smul Af x]
    unfold r
    rw [smul_smul, ← map_ofNat (algebraMap ℚ Af) 2,
      ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_smul]
  have hf i := (f i).property.row
  have hF i := ((f i).property.fourier ha).row
  exact h.original (frameHaar_hasSplitMajorants b) r (continuous_const_smul (algebraMap ℚ Af (2 : ℚ)⁻¹)) hh
    (adelicFramePairing_add_right σ a) (adelicFramePairing_add_left σ a)
    (measurable_framePairing σ a) (fun i => (hf i).1.measurable) (fun i => (hf i).2.1)
    (adelicFramePairing_swap σ a) (fun i => (hF i).1.measurable) (fun i => (hF i).2.1)
    (fun i => frameFourier_inversion b σ a ha _ (hf i) (hF i))

include ha in
theorem HasFramePhaseBounds.local_bound (h : HasFramePhaseBounds S) (f : W) :
    letI := blockTopology C₀
    letI := blockTopology_locallyCompact C₀
    LocallyFrameBoxDominated (fun g : G => (g f).val) univ := by
  let := blockTopology C₀
  let := blockTopology_locallyCompact C₀
  intro g _
  by_cases hg : g ∈ C₀
  · have hd := frameTestDecay_of_wigner b σ a ha (fun g : C₀ => g.val f) (h.wigner b σ a f)
    obtain ⟨L,hL,φ,hφ⟩ := (hasTestDecay_iff_frameBox _).mp hd
    exact ⟨C₀,blockTopology_open C₀,hg,L,hL,fun _ => φ,continuousOn_const,
      fun g hg => hφ ⟨g,hg⟩⟩
  obtain ⟨-,L,hL,φ,hφ⟩ := (g f).property.2.1
  refine ⟨{g},blockTopology_singleton C₀ hg,rfl,L,hL,fun _ => φ,continuousOn_const,?_⟩
  rintro _ rfl
  exact hφ

end Langlands.Global.WeilSiegel
