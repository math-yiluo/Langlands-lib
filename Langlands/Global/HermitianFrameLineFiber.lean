import Langlands.Global.HermitianFrameLineKernel
import Langlands.Global.SimilitudeFiniteCongruenceHaar
import Langlands.Analysis.Local.OpenImageWeilProductMass

/-! # Weil normalization on products of line isometries -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory
open scoped TensorProduct ENNReal NNReal Classical
open Langlands.QuotientIntegration Topology Set MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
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
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
local notation "a₂" => ((1 : Af) ⊗ₜ[ℚ] (a:B))
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "L₁" => frameLineGroup S (realLevel σ a)
local notation "L₂" => frameLineGroup W a₂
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
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ _
private local instance : SecondCountableTopology Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
private local instance : SecondCountableTopology Bfˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
private local instance : LocallyCompactSpace Bfˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : LocallyCompactSpace L₂ := (isClosed_frameLineGroup W a₂).locallyCompactSpace
private local instance : SecondCountableTopology L₂ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
local notation "L" => adelicFrameLineGroup σ a
attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance (ρ : AlgebraInvolution ℚ B) : T2Space ρ.SlicePoints :=
  ρ.slicePoints_t2Space
private local instance (ρ : AlgebraInvolution ℚ B) : LocallyCompactSpace ρ.SlicePoints :=
  ρ.slicePoints_locallyCompactSpace
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.SlicePoints := by
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  let : SecondCountableTopology ρ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (ρ.realSlice : Set (ρ.Points ℝ))
  let : SecondCountableTopology ρ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology ρ (FiniteAdeles ℚ)
  exact inferInstanceAs (SecondCountableTopology (ρ.realSlice × ρ.FiniteAdelicPoints))

private local instance (ρ : AlgebraInvolution ℚ B) : BorelSpace ρ.FiniteAdelicPoints := ⟨rfl⟩

variable {ν : Measure τ.realSlice}
    {μ : Measure τ.FiniteAdelicPoints} {m : Measure τ.SlicePoints}
    {Q : Type*} [CommGroup Q] [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {p : τ.SlicePoints →* Q} {j : Q → ℝˣ × Afˣ}

/-- The mass of the multiplier set with real slice multiplier fixed at one. -/
def frameMultiplierMass (j : Q → ℝˣ × Afˣ) (δ : Measure Q) (C : Set Afˣ) : ℝ≥0∞ :=
  δ (j ⁻¹' ({1} ×ˢ C))

namespace IsFrameAdjoint

variable (ht : IsFrameAdjoint σ (a:B) τ) (hc : HasSliceMultiplierCoordinates τ p j)
local notation "K" => p.rangeRestrict.ker
local notation "e" => ht.multiplierKernelEquiv (a := a) hc
local notation "i" => ht.realInclusion (a := a)
local notation "l" => ht.finiteInclusion

section Pullback
omit [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]

/-- Fixing the measure on the real line determines a finite adelic Haar factor
for the pullback of any Haar measure from the kernel. -/
theorem exists_frameLineProduct
    (ν : Measure τ.realSlice) [ν.IsHaarMeasure] (η : Measure K) [η.IsHaarMeasure] :
    ∃ ρ : Measure L₂, ρ.IsHaarMeasure ∧ η.map (e).symm = frameLineProduct a ht ν ρ := by
  let : LocallyCompactSpace K := (e).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology K := (e).symm.toHomeomorph.isEmbedding.secondCountableTopology
  let : (η.map (e).symm).IsHaarMeasure := (e).symm.isHaarMeasure_map η
  let : (ν.comap (i)).IsHaarMeasure := ht.haar_realInclusion (a := a) ν
  let ρ₀ : Measure L₂ := Measure.haar
  let θ := (ν.comap (i)).prod ρ₀
  let c := haarScalarFactor (η.map (e).symm) θ
  have hpos : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  refine ⟨c • ρ₀, IsHaarMeasure.nnreal_smul _ hpos.ne', ?_⟩
  rw [frameLineProduct, Measure.prod_smul_right]
  exact isMulLeftInvariant_eq_smul _ _

private theorem measure_fiber_prod {ρ : Measure L₂} [ρ.IsHaarMeasure]
    (η : Measure K) [η.IsMulRightInvariant]
    (hη : η.map (e).symm = frameLineProduct a ht ν ρ)
    {U : Set τ.realSlice} (hU : U ⊆ Set.range (i))
    (D : Subgroup τ.FiniteAdelicPoints) (g : τ.SlicePoints)
    (hg : g ∈ U ×ˢ (D : Set τ.FiniteAdelicPoints)) :
    η (rightCosetFiber K (U ×ˢ (D : Set τ.FiniteAdelicPoints)) g) =
      ν U * ρ ((l) ⁻¹' (D : Set τ.FiniteAdelicPoints)) := by
  let t : K := ⟨(g.1,1), (hc.mem_ker _).mpr
    ⟨(ht.mem_range_realInclusion (a := a) g.1).mp (hU hg.1), _root_.map_one _⟩⟩
  let F := ((i) ⁻¹' U) ×ˢ ((l) ⁻¹' (D : Set τ.FiniteAdelicPoints))
  have he (k : K) : ((i) ((e).symm k).1,(l) ((e).symm k).2) = k.val :=
    congrArg Subtype.val ((e).apply_symm_apply k)
  have hset : rightCosetFiber K (U ×ˢ (D : Set τ.FiniteAdelicPoints)) g =
      (fun k : K => k * t) ⁻¹' ((e).symm ⁻¹' F) := by
    ext k
    change (k.val.1 * g.1 ∈ U ∧ k.val.2 * g.2 ∈ D) ↔
      (((i) ((e).symm (k * t)).1,(l) ((e).symm (k * t)).2) ∈ U ×ˢ (D : Set τ.FiniteAdelicPoints))
    rw [he]
    change (k.val.1 * g.1 ∈ U ∧ k.val.2 * g.2 ∈ D) ↔
      (k.val.1 * g.1 ∈ U ∧ k.val.2 * 1 ∈ D)
    rw [mul_one, D.mul_mem_cancel_right hg.2]
  have hm : η.map (e).symm F = η ((e).symm ⁻¹' F) :=
    (e).symm.toHomeomorph.toMeasurableEquiv.map_apply F
  rw [hset, measure_preimage_mul_right, ← hm, hη, frameLineProduct]
  dsimp only [F]
  refine (Measure.prod_prod (μ := ν.comap (i)) (ν := ρ) ((i) ⁻¹' U) ((l) ⁻¹' (D : Set τ.FiniteAdelicPoints))).trans ?_
  rw [(ht.isOpenEmbedding_realInclusion (a := a)).measurableEmbedding.comap_apply,
    Set.image_preimage_eq_of_subset hU]

end Pullback

variable [T2Space Q] {δ : Measure Q} [δ.IsHaarMeasure]

private theorem measure_compactOpenSubgroup (hm : τ.IsSliceProductHaar ν μ m)
    (hp : Continuous p) (ho : IsOpenMap p)
    (w : OpenImageKernelWeilData p τ.rationalSliceSubgroup m δ)
    {ρ : Measure L₂} [ρ.IsHaarMeasure]
    (hη : w.kernelMeasure.map (e).symm = frameLineProduct a ht ν ρ)
    (D : Subgroup τ.FiniteAdelicPoints) (hD : IsCompact (D : Set τ.FiniteAdelicPoints))
    (hd : IsOpen (D : Set τ.FiniteAdelicPoints)) :
    let v := frameMultiplierMass j δ (Points.multiplier τ Af '' (D : Set τ.FiniteAdelicPoints))
    v ≠ 0 ∧ v ≠ ∞ ∧ ρ ((l) ⁻¹' (D : Set τ.FiniteAdelicPoints)) * v = μ D := by
  let := hm.slice_haar
  let := hm.haar
  let := w.kernelRightInvariant
  let : LocallyCompactSpace (τ.Points ℝ) := τ.points_locallyCompactSpace ℝ
  let : LocallyCompactSpace τ.realSlice := τ.isClosed_realSlice.locallyCompactSpace
  have hi := ht.isOpenEmbedding_realInclusion (a := a)
  obtain ⟨C,hC,h1,hs⟩ := exists_compact_subset hi.isOpen_range (Set.mem_range_self (f := i) 1)
  let U := interior C
  have hU : U ⊆ Set.range (i) := interior_subset.trans hs
  have hu : U.Nonempty := ⟨_,h1⟩
  have hpos : ν U ≠ 0 := (isOpen_interior.measure_pos ν hu).ne'
  have hfin : ν U ≠ ∞ := (lt_of_le_of_lt (measure_mono interior_subset) hC.measure_lt_top).ne
  let X : Set τ.SlicePoints := U ×ˢ (D : Set τ.FiniteAdelicPoints)
  have hx : IsOpen X := isOpen_interior.prod hd
  have he : p '' X = j ⁻¹' ({1} ×ˢ (Points.multiplier τ Af '' (D : Set τ.FiniteAdelicPoints))) :=
    hc.image_prod hu (fun x h => (ht.mem_range_realInclusion (a := a) x).mp (hU h)) D
  have hk : IsCompact (p '' X) := by
    rw [he, ← hc.image_prod (Set.singleton_nonempty (1 : τ.realSlice)) (by
      rintro _ rfl
      exact _root_.map_one (Points.multiplier τ ℝ))]
    exact (isCompact_singleton.prod hD).image hp
  have hx' : X.Nonempty := hu.prod ⟨1,D.one_mem⟩
  have htgt : frameMultiplierMass j δ (Points.multiplier τ Af '' (D : Set τ.FiniteAdelicPoints)) =
      δ (p '' X) := congrArg δ he.symm
  dsimp only
  rw [htgt]
  refine ⟨((ho X hx).measure_pos δ (hx'.image p)).ne', hk.measure_lt_top.ne, ?_⟩
  have hmX := w.measure_eq_mul_of_constant_fiber_mass hp ho hx
    (ν U * ρ ((l) ⁻¹' (D : Set τ.FiniteAdelicPoints)))
    (fun g hg => ht.measure_fiber_prod hc w.kernelMeasure hη hU D g hg)
  have hrect : m X = ν U * μ D := hm.rectangle U D isOpen_interior.measurableSet hd.measurableSet
  rw [hrect,mul_assoc] at hmX
  exact (ENNReal.mul_right_inj hpos hfin).mp hmX.symm

/-- For the Weil normalization on the multiplier kernel, the finite factor of
the transported kernel Haar satisfies the congruence factorization. -/
theorem exists_frameLineFactorization [Nontrivial B] (hm : τ.IsSliceProductHaar ν μ m)
    (hp : Continuous p) (ho : IsOpenMap p)
    (w : OpenImageKernelWeilData p τ.rationalSliceSubgroup m δ) :
    ∃ ρ : Measure L₂, ρ.IsHaarMeasure ∧ w.kernelMeasure.map (e).symm = frameLineProduct a ht ν ρ ∧
      HasFrameLineFactorization a ht μ ρ (frameMultiplierMass j δ) := by
  let := hm.slice_haar
  let := w.kernelHaar
  obtain ⟨ρ,hρ,hη⟩ := ht.exists_frameLineProduct hc ν w.kernelMeasure
  refine ⟨ρ,hρ,hη,?_⟩
  intro Γ hΓ N hn
  obtain ⟨hk,ho'⟩ := τ.isCompact_isOpen_congruencePoints Γ hΓ.fg hΓ.span hn
  unfold frameMultiplierLevel
  rw [τ.congruencePoints_eq_orderCongruenceSubgroup Γ hn] at hk ho' ⊢
  exact ht.measure_compactOpenSubgroup hc hm hp ho w hη _ hk ho'

end IsFrameAdjoint
end Langlands.Global.WeilSiegel
