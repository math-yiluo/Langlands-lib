import Langlands.Global.HermitianFrameLineProduct
import Langlands.Global.SimilitudeMultiplierCoordinates
import Langlands.Shimura.Unitary.UnitaryLocalPoints

/-! # The unitary line as the kernel of the slice multiplier -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel
open _root_.Topology

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
local notation "a₂" => ((1 : Af) ⊗ₜ[ℚ] (a:B))
local notation "W" => σ.baseChange Af
local notation "L₂" => frameLineGroup W a₂
local notation "L" => adelicFrameLineGroup σ a
local notation "T" => τ.baseChange Af

namespace IsFrameAdjoint

variable (ht : IsFrameAdjoint σ (a:B) τ)

omit [Module.Finite ℚ B] in
theorem mem_range_finiteInclusion (x : τ.FiniteAdelicPoints) :
    x ∈ ht.finiteInclusion.range ↔ Points.multiplier τ Af x = 1 := by
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · intro hx
    obtain ⟨y,rfl⟩ := ((T).mem_range_unitaryInclusion x).mpr hx
    refine ⟨(ht.baseChange Af).equiv.symm y,?_⟩
    change (T).unitaryInclusion ((ht.baseChange Af).equiv _) = _
    rw [MulEquiv.apply_symm_apply]

omit [Module.Finite ℚ B] in
theorem isEmbedding_finiteInclusion : IsEmbedding ht.finiteInclusion := by
  have hc : Continuous ht.finiteInclusion := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const
  have hu : Continuous (fun g : τ.FiniteAdelicPoints => g.val.1) :=
    continuous_fst.comp continuous_subtype_val
  exact IsEmbedding.of_comp hc hu (show IsEmbedding (Subtype.val : L₂ → Bfˣ) from IsEmbedding.subtypeVal)

/-- A pair of line isometries gives a slice point with both multipliers one. -/
def sliceInclusion (ht : IsFrameAdjoint σ (a:B) τ) : L →* τ.SlicePoints :=
  (ht.realInclusion (a := a)).prodMap ht.finiteInclusion

theorem isEmbedding_sliceInclusion : IsEmbedding (ht.sliceInclusion (a := a)) :=
  (ht.isOpenEmbedding_realInclusion (a := a)).toIsEmbedding.prodMap ht.isEmbedding_finiteInclusion

variable {Q : Type*} [Group Q] {p : τ.SlicePoints →* Q} {j : Q → ℝˣ × Afˣ}
    (hc : HasSliceMultiplierCoordinates τ p j)

local notation "K" => p.rangeRestrict.ker
local notation "i" => ht.sliceInclusion (a := a)

omit [Module.Finite ℚ B] in
/-- The line inclusion has image precisely the multiplier kernel. -/
theorem range_sliceInclusion (hc : HasSliceMultiplierCoordinates τ p j) : (i).range = K := by
  ext x
  rw [hc.mem_ker]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨u,hu⟩ := (ht.mem_range_realInclusion (a := a) x.1).mpr hx
    obtain ⟨v,hv⟩ := (ht.mem_range_finiteInclusion x.2).mpr hy
    exact ⟨(u,v), Prod.ext hu hv⟩

/-- The topological group isomorphism from the adelic line to the kernel. -/
def multiplierKernelEquiv
    (hc : HasSliceMultiplierCoordinates τ p j) : L ≃ₜ* K := by
  have hi (x : L) : i x ∈ K := (hc.mem_ker _).mpr ⟨rfl,rfl⟩
  let q := (i).codRestrict K hi
  have hq : IsEmbedding q := (ht.isEmbedding_sliceInclusion (a := a)).codRestrict _ _
  have hs : Function.Surjective q := by
    intro x
    obtain ⟨y,hy⟩ := show x.val ∈ (i).range by rw [ht.range_sliceInclusion (a := a) hc]; exact x.property
    exact ⟨y,Subtype.ext hy⟩
  let m := MulEquiv.ofBijective q ⟨hq.injective,hs⟩
  exact { m, m.toEquiv.toHomeomorphOfIsInducing hq.isInducing with }

local notation "e" => ht.multiplierKernelEquiv (a := a) hc

theorem multiplierKernelEquiv_val (x : L) : (e x).val = i x := rfl

omit [Module.Finite ℚ B] in
private theorem diagonal_unitaryInclusion (S : Type) [CommRing S] [Algebra ℚ S]
    (x : τ.unitary) : τ.diagonalPoints S (τ.unitaryInclusion x) =
      (τ.baseChange S).unitaryInclusion (extendUnitary τ S x) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  exact _root_.map_one (Units.map (algebraMap ℚ S).toMonoidHom)

omit [Module.Finite ℚ B] in
theorem sliceInclusion_diagonal (x : frameLineGroup σ (a:B)) :
    i (frameLineDiagonal σ a x) = τ.rationalSlicePoint (τ.unitaryInclusion (ht.equiv x)) := by
  let y := τ.diagonalPoints ℝ (τ.unitaryInclusion (ht.equiv x))
  have hy : Points.multiplier τ ℝ y = 1 := by
    rw [show y = _ from diagonal_unitaryInclusion ℝ (ht.equiv x)]
    rfl
  have hs : τ.sliceScale y = 1 := by
    apply Units.ext
    simp [sliceScale,hy]
  refine Prod.ext (Subtype.ext ?_) (diagonal_unitaryInclusion Af (ht.equiv x)).symm
  change (τ.baseChange ℝ).unitaryInclusion (extendUnitary τ ℝ (ht.equiv x)) =
    (τ.realScalarPoint (τ.sliceScale y))⁻¹ * y
  rw [hs,_root_.map_one,inv_one,one_mul]
  exact (diagonal_unitaryInclusion ℝ (ht.equiv x)).symm

omit [Module.Finite ℚ B] in
private theorem multiplier_eq_one_of_finite (x : τ.similitudes)
    (h : Points.multiplier τ Af (τ.rationalSlicePoint x).2 = 1) : τ.multiplier x = 1 := by
  let v : FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial Af := (RestrictedProduct.evalRingHom (FiniteCompletion ℚ) v).domain_nontrivial
  let f := (algebraMap ℚ Af).toMonoidHom
  exact Units.map_injective (f := f) (algebraMap ℚ Af).injective
    (h.trans (_root_.map_one (Units.map f)).symm)

/-- The rational line subgroup corresponds to the rational slice points in the kernel. -/
theorem map_frameLineDiagonal_multiplierKernelEquiv :
    (frameLineDiagonal σ a).range.map (e).toMonoidHom = τ.rationalSliceSubgroup.subgroupOf K := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨τ.unitaryInclusion (ht.equiv y), (ht.sliceInclusion_diagonal (a := a) y).symm⟩
  · rintro ⟨y,hy⟩
    change τ.rationalSlicePoint y = x.val at hy
    have hm := (hc.mem_ker x.val).mp x.property
    rw [← hy] at hm
    have hu := multiplier_eq_one_of_finite (τ := τ) y hm.2
    obtain ⟨z,rfl⟩ := (τ.mem_range_unitaryInclusion y).mpr hu
    let w := ht.equiv.symm z
    refine ⟨frameLineDiagonal σ a w, ⟨w,rfl⟩,Subtype.ext ?_⟩
    change i (frameLineDiagonal σ a w) = x.val
    rw [ht.sliceInclusion_diagonal (a := a), show ht.equiv w = z from ht.equiv.apply_symm_apply z]
    exact hy

end IsFrameAdjoint
end Langlands.Global.WeilSiegel
