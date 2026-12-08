import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedDiscreteProductPresentation

/-!
# Induction of real standard list models

Inducing real standard modules given by lists amounts to flattening the lists with their
block twists. In the scalar function realization this gives equality of the K-finite
subspaces of functions on the ambient group.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open LeviTensor

set_option backward.isDefEq.respectTransparency false

namespace LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The tensor operator of identity maps is the identity on the space of functions on the Levi. -/
theorem tensorOp_id : tensorOp (F := F) (B := B) (fun _ => LinearMap.id) = 1 := by
  have h (i : Fin B.length) : coordApply (F := F) i LinearMap.id = 1 := by
    ext φ m
    rw [coordApply_apply, LinearMap.id_apply, Function.update_eq_self, Module.End.one_apply]
  simp [tensorOp, h]

/-- Transfer by identity maps of the inducing functions preserves the scalar function. -/
theorem TransferData.transfer_eq_self_of_maps_id {s : Fin B.length → ℂ}
    {V : ∀ i, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (D : TransferData F B s V) (hD : ∀ i, D.L i = LinearMap.id)
    (κ : CompactFactor F N) {f : Langlands.GeneralLinear N F → ℂ} (hf : f ∈ D.S) :
    D.transfer κ f = f := by
  funext g
  rw [TransferData.transfer_apply, show D.L = (fun _ => LinearMap.id) from funext hD,
    tensorOp_id, Module.End.one_apply, apply_eq_slice_part s κ (D.invariant f hf) g]

end LeviTensor

variable {N : ℕ} {B : BlockShape N}

/-- The family of smooth real standard models given by one list per block. -/
def realStandardListBlocks (B : BlockShape N) (dss : Fin B.length → List RealBlock) : Blocks ℝ B :=
  fun i => realStandardBlock (B.size i) (dss i)

/-- The concatenation of the real lists after the corresponding complex determinant twists. -/
def realTwistedFlatten {m : ℕ} (dss : Fin m → List RealBlock) (s : Fin m → ℂ) : List RealBlock :=
  RealLeviSlices.flat (fun i => (dss i).map (RealComplexTwist.realBlockComplexTwist (s i)))

variable (dss : Fin B.length → List RealBlock) (s : Fin B.length → ℂ)
  (hsize : ∀ i, realRank (dss i) = B.size i)

include hsize

private theorem size_twistedLists :
    RealLeviSlices.sz (fun i => (dss i).map (RealComplexTwist.realBlockComplexTwist (s i))) =
      B.size := by
  funext i
  exact (RealComplexTwist.realRank_map_realBlockComplexTwist _ _).trans (hsize i)

/-- The rank of the concatenation is the sum of the sizes of the coarse blocks. -/
theorem realRank_realTwistedFlatten : realRank (realTwistedFlatten dss s) = N := by
  rw [realTwistedFlatten, RealLeviSlices.realRank_flat, size_twistedLists dss s hsize, B.sum_eq]

/-- The Borel character at an entry is the character of the finer block times the coarse twist. -/
theorem realPositionCharacter_realTwistedFlatten (i : Fin B.length) (a : Fin (B.size i))
    (t : ℝˣ) :
    realPositionCharacter (realTwistedFlatten dss s) (B.indexEquiv ⟨i, a⟩) t =
      realPositionCharacter (dss i) a t * ((‖(t : ℝ)‖ ^ Module.finrank ℝ ℝ : ℝ) : ℂ) ^ s i := by
  have hsz := size_twistedLists dss s hsize
  have h := RealLeviSlices.realPositionCharacter_flat
    (fun j => (dss j).map (RealComplexTwist.realBlockComplexTwist (s j))) i a
    (by rw [hsz]; exact a.2)
  rw [hsz] at h
  rw [realTwistedFlatten, val_indexEquiv, h, Module.finrank_self, pow_one, Real.norm_eq_abs]
  exact RealComplexTwist.realPositionCharacter_map_complexTwist (s i) (dss i) a
    (by rw [hsize]; exact a.2) t

/-- A rank-two block at a given position in a list appears at the corresponding flattened position. -/
theorem realInducedBlockAt_realTwistedFlatten (i : Fin B.length) {a : ℕ} (ha : a < B.size i) :
    realInducedBlockAt (realTwistedFlatten dss s) (RealLeviChart.start B.size i + a) =
      (realInducedBlockAt (dss i) a).map fun d => characterOfParams d.weight (d.exponent + s i) := by
  have hsz := size_twistedLists dss s hsize
  have h := RealLeviSlices.realInducedBlockAt_flat
    (fun j => (dss j).map (RealComplexTwist.realBlockComplexTwist (s j))) i a
    (by rw [hsz]; exact ha)
  rw [hsz] at h
  rw [realTwistedFlatten, h]
  exact RealComplexTwist.realInducedBlockAt_map_complexTwist (s i) (dss i) a

private theorem blockRestriction_mem_standardList
    {f : Langlands.GeneralLinear N ℝ → ℂ} (hf : f ∈ realStandardModule N (realTwistedFlatten dss s))
    (i : Fin B.length) : blockRestriction s i f ∈ realStandardModule (B.size i) (dss i) := by
  refine ⟨blockRestriction_mem_principalSeries (χ := realPositionCharacter (realTwistedFlatten dss s))
    (χb := fun j => realPositionCharacter (dss j)) (realPositionCharacter_realTwistedFlatten dss s hsize)
    (fun j a => RealLeviSlices.realPositionCharacter_one _ _) hf.1 i,
    fun p d hd k hk g => ?_⟩
  have ha := realInducedBlockAt_lt hd
  rw [hsize i] at ha
  refine blockFourierCoefficient_blockRestriction_eq_zero s ha (fun g' => ?_) g
  have hd' := realInducedBlockAt_realTwistedFlatten dss s hsize i (a := p) (by omega)
  rw [hd, Option.map_some] at hd'
  exact hf.2 _ _ hd' k (by rwa [characterOfParams_weight]) g'

private theorem transfer_mem_standardList
    (D : TransferData ℝ B s fun i =>
      kFiniteFunctions (realStandardModule (B.size i) (dss i)) (unitaryCompact ℝ (B.size i)))
    (κ : CompactFactor ℝ N) {f : Langlands.GeneralLinear N ℝ → ℂ} (hf : f ∈ D.S) :
    D.transfer κ f ∈ realStandardModule N (realTwistedFlatten dss s) := by
  refine ⟨D.transfer_mem_principalSeries κ (χb := fun j => realPositionCharacter (dss j))
    (realPositionCharacter_realTwistedFlatten dss s hsize) (fun i v hv => hv.1.1) hf,
    fun p d hd k hk g => ?_⟩
  have hp : p < N := by
    have h := realInducedBlockAt_lt hd
    rw [realRank_realTwistedFlatten dss s hsize] at h
    omega
  obtain ⟨⟨i, a⟩, hia⟩ := B.indexEquiv.surjective ⟨p, hp⟩
  have hpa : p = RealLeviChart.start B.size i + a := by rw [← val_indexEquiv, hia]
  subst hpa
  rw [realInducedBlockAt_realTwistedFlatten dss s hsize i a.2] at hd
  obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hd
  have ha := realInducedBlockAt_lt hd₀
  rw [hsize i] at ha
  refine D.blockFourierCoefficient_transfer_eq_zero κ
    (V' := fun i => realStandardModule (B.size i) (dss i)) (fun i v hv => hv.1)
    (fun i t v hv => rightTranslation_mem_realStandardModule_of_mem hv t) ha
    (fun v hv => hv.1.1.continuous) (fun v hv => ?_) hf g
  rw [characterOfParams_weight] at hk
  exact hv.2 a d₀ hd₀ k hk 1

/-- The induced K-finite real standard list models are the K-finite model of the flattened list. -/
theorem inducedKFinite_realStandardListBlocks :
    inducedKFinite (realStandardListBlocks B dss) s =
      kFiniteFunctions (realStandardModule N (realTwistedFlatten dss s)) (unitaryCompact ℝ N) := by
  let δ := realStandardListBlocks B dss
  let V := realStandardModule N (realTwistedFlatten dss s)
  let U (i : Fin B.length) := kFiniteFunctions (realStandardModule (B.size i) (dss i))
    (unitaryCompact ℝ (B.size i))
  let κ := realCompactFactor N
  have hU (i) (v) (hv : v ∈ U i) := contMDiff_of_mem_realStandardModule hv.1
  apply le_antisymm
  · intro f hf
    let D : TransferData ℝ B s U := inducedTransferData s δ hU (fun _ => LinearMap.id)
      (fun _ _ hv => hv) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    rw [← D.transfer_eq_self_of_maps_id (fun _ => rfl) κ hf]
    exact D.transfer_mem_kFiniteFunctions κ hf (transfer_mem_standardList dss s hsize D κ hf)
  · intro f hf
    let D : TransferData ℝ B s (fun i => (δ i).KFinite) :=
      restrictionTransferData s (χ := realPositionCharacter (realTwistedFlatten dss s))
        (χb := fun j => realPositionCharacter (dss j))
        (realPositionCharacter_realTwistedFlatten dss s hsize)
        (fun j a => RealLeviSlices.realPositionCharacter_one _ _)
        (kFiniteFunctions V (unitaryCompact ℝ N)) (fun _ hh => hh.1.1)
        (fun _ hh => hh.2)
        (fun _ hh k hk => rightTranslation_mem_kFiniteFunctions V _
          (fun k _ f h => rightTranslation_mem_realStandardModule_of_mem h k) hh hk)
        (fun _ hh X => ⟨rightDerivative_mem_realStandardModule_of_mem hh.1 X,
          rightDerivative_mem_kFiniteFunctions_realStandardModule _ _ hh X |>.2⟩)
        U (fun i f hh => ⟨blockRestriction_mem_standardList dss s hsize hh.1 i,
          (mem_kFiniteVectors_iff _ _ _).mpr
            (finiteDimensional_blockRestriction_translates s i ((mem_kFiniteVectors_iff _ _ _).mp hh.2))⟩)
        hU hU (fun _ => LinearMap.id) (fun _ _ hv => hv)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    rw [← D.transfer_eq_self_of_maps_id (fun _ => rfl) κ hf]
    exact D.transfer_mem_inducedKFinite κ hf

end Langlands.NormalizedIntertwining.Archimedean
