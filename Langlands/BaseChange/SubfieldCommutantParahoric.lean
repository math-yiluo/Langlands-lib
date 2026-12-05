import Langlands.BaseChange.SubfieldCommutantGroup
import Langlands.BaseChange.SubfieldStandardChain
import Langlands.BaseChange.RepeatedBlockShape
import Langlands.BushnellKutzko.SplitTypeJacquet.CentralizerChain
import Langlands.BushnellKutzko.SplitTypeJacquet.LayerCoordinates
import Langlands.BushnellKutzko.SplitTypeJacquet.LayerTransport
import Langlands.BushnellKutzko.SimpleCharacterTransferRelative

/-! # The parahoric subgroup of the group of `E`-linear elements

Let `E/F` be a finite extension of non-archimedean local fields acting `F`-linearly on `F^n`,
and let `G'` be the group of `E`-linear elements of `GL_n(F)` (`subfieldCommutant`). For an
`𝔬_F`-lattice chain normalized by `E^×`, a basis of `F^n` over `E` adapted to the same chain over
`𝔬_E` identifies `G'` with `GL_{n'}(E)`, `n' = dim_E F^n`; the elements of `G'` in the unit group
of the chain become the standard parahoric subgroup `J0 E (blkOf α')` of the block shape `α'`
listing the layer dimensions over the residue field of `E` in reversed order, and the
`F`-determinant becomes the norm of the `E`-determinant. For the composition chain of `α^e`
(`e` the ramification index and `f` the residue degree of `E/F`), `α'` has as many blocks as `α`
and `f α' = α`: this is the equality `I_{α^e} ∩ G' = I_{α', G'}` of Waldspurger VI 3–VI 4. See the
paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open ValuativeRel IsLocalRing Langlands.BushnellKutzko Langlands.GeneralLinear
open Langlands.BushnellKutzko.SplitTypeJacquet Langlands.Geometric SubfieldCommutantGroup

universe uF uE u v

namespace SubfieldCommutantParahoric

section Restriction

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  {n : ℕ} [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An `E`-linear element of `GL_n(F)` lies in a unit filtration group of an `𝔬_F`-lattice
chain exactly when, as an `E`-linear automorphism, it lies in the same group of a chain over a
ring of scalars of `E` with the same lattices. -/
theorem toLin_mem_unitFiltration_iff (𝓛 : LatticeChain 𝒪[F] F (Fin n → F)) {O : Type*}
    [CommRing O] [Algebra O E] [Module O (Fin n → F)] [IsScalarTower O E (Fin n → F)]
    (C : LatticeChain O E (Fin n → F)) (hC : ∀ i v, v ∈ C.lattice i ↔ v ∈ 𝓛.lattice i) (k : ℕ)
    (g : subfieldCommutant F E n) :
    Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) F) ∈ 𝓛.unitFiltration k ↔
      (subfieldCommutantEquiv g : (Module.End E (Fin n → F))ˣ) ∈ C.unitFiltration k := by
  have h : relativeEndUnits (F := F) (V := Fin n → F) E
      (subfieldCommutantEquiv g : (Module.End E (Fin n → F))ˣ) =
      Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) F) := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    rfl
  rw [← h]
  exact 𝓛.mem_unitFiltration_restrictScalars_iff C hC k _

end Restriction

section Coordinates

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsDiscreteValuationRing (subfieldIntegers F E)]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
  {n : ℕ} [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
  (𝓛 : LatticeChain 𝒪[F] F (Fin n → F))
  (hE : ∀ a : Eˣ, subfieldUnits F E (Fin n → F) a ∈ 𝓛.stabilizer)

local notation "L_E" => 𝓛.subfieldChain E hE
local notation "C" => centralizerChain φ hφ 𝓛 hE
local notation "kE" => ResidueField (subfieldIntegers F E)

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- The layers of the chain over `𝔬_E` are finite-dimensional over the residue field of `E`. -/
theorem finite_layer (i : ℤ) : Module.Finite kE ((L_E).Layer i) := by
  have : Module.Finite (subfieldIntegers F E) ((L_E).lattice i) :=
    Module.Finite.iff_fg.mpr ((L_E).fg_lattice i)
  exact Module.Finite.of_restrictScalars_finite (subfieldIntegers F E) _ _

/-- The dimension over the residue field of `E` of the layer `i` of the chain over `𝔬_E`. -/
def layerDim (i : ℤ) : ℕ := Module.finrank kE ((L_E).Layer i)

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem layerDim_pos (i : ℤ) : 0 < layerDim 𝓛 hE i := by
  have := finite_layer 𝓛 hE i
  have := (L_E).layer_nontrivial i
  exact Module.finrank_pos

/-- A basis over the residue field of `E` of the layer `i` of the chain over `𝒪[E]`. -/
def commutantLayerBasis (i : ℤ) : Module.Basis (Fin (layerDim 𝓛 hE i)) 𝓀[E] ((C).Layer i) :=
  haveI := finite_layer 𝓛 hE i
  haveI : Module.Free kE ((L_E).Layer i) := Module.Free.of_divisionRing _ _
  transportBasis φ hφ 𝓛 hE i (Module.finBasis kE ((L_E).Layer i))

/-- The layer bases indexed by the first period of the chain over `𝒪[E]`. -/
def commutantBases (i : Fin (C).period) :
    Module.Basis (Fin (layerDim 𝓛 hE ((i : ℕ) : ℤ))) 𝓀[E] ((C).Layer ((i : ℕ) : ℤ)) :=
  commutantLayerBasis φ hφ 𝓛 hE ((i : ℕ) : ℤ)

theorem sum_layerDim :
    ∑ i : Fin (C).period, layerDim 𝓛 hE (((Fin.revPerm i : Fin (C).period) : ℕ) : ℤ) =
      Module.finrank E (Fin n → F) := by
  rw [Equiv.sum_comp Fin.revPerm (fun i : Fin (C).period => layerDim 𝓛 hE ((i : ℕ) : ℤ))]
  have h := Module.finrank_eq_card_basis
    (adaptedBasis (C) (commutantBases φ hφ 𝓛 hE) (unif_irreducible (F := E)))
  rw [Fintype.card_sigma] at h
  simpa using h.symm

/-- The block shape of the layer dimensions over the residue field of `E`, in reversed order. -/
def commutantShape : BlockShape (Module.finrank E (Fin n → F)) where
  length := (C).period
  size i := layerDim 𝓛 hE (((Fin.revPerm i : Fin (C).period) : ℕ) : ℤ)
  positive _ := layerDim_pos 𝓛 hE _
  sum_eq := sum_layerDim φ hφ 𝓛 hE

/-- Coordinates numbered by the layers, the blocks being the layers in reversed order. -/
def commutantEquiv :
    Fin (Module.finrank E (Fin n → F)) ≃ Σ i : Fin (C).period, Fin (layerDim 𝓛 hE ((i : ℕ) : ℤ)) :=
  (commutantShape φ hφ 𝓛 hE).indexEquiv.symm.trans
    (Equiv.sigmaCongrLeft (β := fun i : Fin (C).period => Fin (layerDim 𝓛 hE ((i : ℕ) : ℤ)))
      Fin.revPerm)

theorem commutantEquiv_fst (c : Fin (Module.finrank E (Fin n → F))) :
    (commutantEquiv φ hφ 𝓛 hE c).1 =
      Fin.revPerm (blockIndex (commutantShape φ hφ 𝓛 hE) c) := rfl

theorem commutantEquiv_lt_iff (c c' : Fin (Module.finrank E (Fin n → F))) :
    ((commutantEquiv φ hφ 𝓛 hE c).1 : ℕ) < ((commutantEquiv φ hφ 𝓛 hE c').1 : ℕ) ↔
      blkOf (commutantShape φ hφ 𝓛 hE) c' < blkOf (commutantShape φ hφ 𝓛 hE) c := by
  rw [commutantEquiv_fst, commutantEquiv_fst, ← Fin.lt_def, Fin.revPerm_apply, Fin.revPerm_apply,
    Fin.rev_lt_rev]
  rfl

/-- The identification of `G'` with `GL_{n'}(E)` through the basis adapted to the chain. -/
def commutantCoordinates :
    subfieldCommutant F E n ≃* GL (Fin (Module.finrank E (Fin n → F))) E :=
  subfieldCommutantEquiv.trans
    (stdToAut (C) (commutantBases φ hφ 𝓛 hE) (unif_irreducible (F := E))
      (commutantEquiv φ hφ 𝓛 hE)).symm

theorem stdToAut_commutantCoordinates (g : subfieldCommutant F E n) :
    stdToAut (C) (commutantBases φ hφ 𝓛 hE) (unif_irreducible (F := E))
        (commutantEquiv φ hφ 𝓛 hE) (commutantCoordinates φ hφ 𝓛 hE g) =
      subfieldCommutantEquiv g := by
  rw [commutantCoordinates, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

/-- An element of `G'` lies in the unit group of the chain exactly when its coordinates lie in
the standard parahoric subgroup `J0 E (blkOf α')`. -/
theorem toLin_mem_unitFiltration_zero_iff (g : subfieldCommutant F E n) :
    Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) F) ∈ 𝓛.unitFiltration 0 ↔
      commutantCoordinates φ hφ 𝓛 hE g ∈ J0 E (blkOf (commutantShape φ hφ 𝓛 hE)) := by
  rw [toLin_mem_unitFiltration_iff 𝓛 (C) (fun i v => mem_centralizerChain_lattice φ hφ 𝓛 hE i v),
    ← stdToAut_commutantCoordinates φ hφ 𝓛 hE g]
  exact stdToAut_mem_unitFiltration_zero_iff (C) _ _ _ (commutantEquiv_lt_iff φ hφ 𝓛 hE) _

/-- The `F`-determinant of an element of `G'` is the norm of the determinant of its
coordinates. -/
theorem det_eq_map_norm_det (g : subfieldCommutant F E n) :
    Matrix.GeneralLinearGroup.det (g : GL (Fin n) F) =
      Units.map (Algebra.norm F : E →* F)
        (Matrix.GeneralLinearGroup.det (commutantCoordinates φ hφ 𝓛 hE g)) := by
  rw [det_subtype_eq_map_norm]
  congr 1
  apply Units.ext
  rw [Units.coe_map, Matrix.GeneralLinearGroup.val_det_apply,
    ← stdToAut_commutantCoordinates φ hφ 𝓛 hE g]
  change LinearMap.det ((stdToAut (C) (commutantBases φ hφ 𝓛 hE) (unif_irreducible (F := E))
    (commutantEquiv φ hφ 𝓛 hE) (commutantCoordinates φ hφ 𝓛 hE g) :
      (Module.End E (Fin n → F))ˣ) : Module.End E (Fin n → F)) = _
  rw [coe_stdToAut, LinearMap.det_toLin]

/-- The coordinates of `g ∈ G'` are the matrix of the `E`-linear map `g` in the basis adapted to
the chain. -/
theorem toLin_commutantCoordinates (g : subfieldCommutant F E n) :
    Matrix.toLin (coordBasis (C) (commutantBases φ hφ 𝓛 hE) (unif_irreducible (F := E))
        (commutantEquiv φ hφ 𝓛 hE))
      (coordBasis (C) (commutantBases φ hφ 𝓛 hE) (unif_irreducible (F := E))
        (commutantEquiv φ hφ 𝓛 hE))
      (commutantCoordinates φ hφ 𝓛 hE g : Matrix _ _ E) = subfieldLinearMap g := by
  rw [← coe_stdToAut, stdToAut_commutantCoordinates]
  rfl

/-- Some `E`-basis of `F^n` has the coordinates of every `g ∈ G'` as the matrix of `g`. -/
theorem exists_basis_toLin_commutantCoordinates :
    ∃ B : Module.Basis (Fin (Module.finrank E (Fin n → F))) E (Fin n → F),
      ∀ g : subfieldCommutant F E n,
        Matrix.toLin B B (commutantCoordinates φ hφ 𝓛 hE g : Matrix _ _ E) = subfieldLinearMap g :=
  ⟨_, toLin_commutantCoordinates φ hφ 𝓛 hE⟩

end Coordinates

section Layers

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
  {n : ℕ} [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
  (𝓛 : LatticeChain 𝒪[F] F (Fin n → F))
  (hE : ∀ a : Eˣ, subfieldUnits F E (Fin n → F) a ∈ 𝓛.stabilizer)

/-- The number of blocks of `α'`, times the ramification index of `E/F`, is the period of the
chain. -/
theorem length_commutantShape_mul :
    ((commutantShape φ hφ 𝓛 hE).length : ℤ) * (subfieldRamificationIndex F E : ℤ) = 𝓛.period := by
  change (((centralizerChain φ hφ 𝓛 hE).period : ℕ) : ℤ) * _ = _
  rw [centralizerChain_period]
  exact SubfieldChainConjugacy.subfieldChain_period_mul_ramification 𝓛 hE

/-- The block `i` of `α'` is the dimension over the residue field of `E` of the layer
`t - 1 - i` of the chain, `t` the number of blocks: that layer has `q^{f α'_i}` elements. -/
theorem natCard_layer_commutantShape (i : Fin (commutantShape φ hφ 𝓛 hE).length) :
    Nat.card (𝓛.Layer (((commutantShape φ hφ 𝓛 hE).length - 1 - (i : ℕ) : ℕ) : ℤ)) =
      Nat.card 𝓀[F] ^ (subfieldResidueDegree F E * (commutantShape φ hφ 𝓛 hE).size i) := by
  have h : ((commutantShape φ hφ 𝓛 hE).length - 1 - (i : ℕ) : ℕ) =
      ((Fin.revPerm i : Fin (centralizerChain φ hφ 𝓛 hE).period) : ℕ) := by
    show _ = (centralizerChain φ hφ 𝓛 hE).period - ((i : ℕ) + 1)
    have := i.isLt
    change (i : ℕ) < (centralizerChain φ hφ 𝓛 hE).period at this
    change (centralizerChain φ hφ 𝓛 hE).period - 1 - (i : ℕ) = _
    omega
  rw [h]
  exact SubfieldStandardChain.natCard_layer_eq_pow_finrank 𝓛 hE _

end Layers

section Composition

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type uE} [Field E] [Algebra F E] [FiniteDimensional F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (φ : subfieldIntegers F E ≃+* 𝒪[E]) (hφ : ∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a)
  {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) {m : ℕ}
  [Module E (Fin (m + 1) → F)] [IsScalarTower F E (Fin (m + 1) → F)]
  {s : ℕ} (α : BlockShape s) (hN : subfieldRamificationIndex F E * s = m + 1)
  (hE : ∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
    (compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).stabilizer)

local notation "αe" => repeatShape α (subfieldRamificationIndex F E) (m + 1) hN
local notation "𝓛e" => compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E] [ValuativeRel E]
  [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Module E (Fin (m + 1) → F)]
  [IsScalarTower F E (Fin (m + 1) → F)] in
include hN in
theorem one_le_ramificationIndex : 1 ≤ subfieldRamificationIndex F E := by
  rcases Nat.eq_zero_or_pos (subfieldRamificationIndex F E) with h | h
  · rw [h, zero_mul] at hN
    omega
  · exact h

/-- For the composition chain of `α^e`, the shape `α'` has as many blocks as `α`. -/
theorem length_commutantShape_repeatShape : (commutantShape φ hφ 𝓛e hE).length = α.length := by
  have h := length_commutantShape_mul φ hφ 𝓛e hE
  rw [period_compositionChain, repeatShape_length] at h
  have h' : (commutantShape φ hφ 𝓛e hE).length * subfieldRamificationIndex F E =
      subfieldRamificationIndex F E * α.length := by exact_mod_cast h
  rw [Nat.mul_comm] at h'
  exact Nat.eq_of_mul_eq_mul_left (one_le_ramificationIndex hN) h'

omit [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
/-- For the composition chain of `α^e`, the layer `i < t` (`t` the number of blocks of `α`) has
dimension `α_{t-1-i} / f` over the residue field of `E`. -/
theorem residueDegree_mul_layerDim (i : Fin α.length) :
    subfieldResidueDegree F E * layerDim 𝓛e hE ((i : ℕ) : ℤ) = α.size i.rev := by
  have he := one_le_ramificationIndex hN
  have hB : (i : ℕ) < (αe).length := by
    rw [repeatShape_length]
    have := i.isLt
    have : α.length ≤ subfieldRamificationIndex F E * α.length := Nat.le_mul_of_pos_left _ he
    omega
  have h1 := SubfieldStandardChain.natCard_layer_eq_pow_finrank 𝓛e hE ((i : ℕ) : ℤ)
  have h2 := SubfieldStandardChain.natCard_layer_compositionChain hϖ (αe) ⟨i, hB⟩
  rw [h1] at h2
  have hq : 2 ≤ Nat.card 𝓀[F] := Finite.one_lt_card
  have h3 := Nat.pow_right_injective hq h2
  rw [layerDim, h3]
  have hk : (subfieldRamificationIndex F E - 1) * α.length + α.length =
      subfieldRamificationIndex F E * α.length := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel he]
  have hlt : (subfieldRamificationIndex F E - 1) * α.length + (i.rev : ℕ) <
      subfieldRamificationIndex F E * α.length := by
    have := i.rev.isLt
    omega
  have hrev : ((⟨i, hB⟩ : Fin (αe).length).rev) =
      ⟨(subfieldRamificationIndex F E - 1) * α.length + (i.rev : ℕ), hlt⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev, repeatShape_length]
    have := i.isLt
    omega
  rw [hrev]
  exact size_repeatShape α _ _ hN _ _ _

/-- For the composition chain of `α^e`, `f α'_i = α_i` for every block `i`. -/
theorem residueDegree_mul_commutantShape_size (i : Fin (commutantShape φ hφ 𝓛e hE).length)
    (j : Fin α.length) (hij : (i : ℕ) = j) :
    subfieldResidueDegree F E * (commutantShape φ hφ 𝓛e hE).size i = α.size j := by
  have hlen : (centralizerChain φ hφ 𝓛e hE).period = α.length :=
    length_commutantShape_repeatShape φ hφ hϖ α hN hE
  have key := residueDegree_mul_layerDim hϖ α hN hE j.rev
  rw [Fin.rev_rev] at key
  rw [← key]
  have hv : ((Fin.revPerm i : Fin (centralizerChain φ hφ 𝓛e hE).period) : ℕ) = (j.rev : ℕ) := by
    show (centralizerChain φ hφ 𝓛e hE).period - ((i : ℕ) + 1) = _
    rw [Fin.val_rev, ← hij]
    have := i.isLt
    change (i : ℕ) < (centralizerChain φ hφ 𝓛e hE).period at this
    omega
  change _ * layerDim 𝓛e hE (((Fin.revPerm i : Fin (centralizerChain φ hφ 𝓛e hE).period) : ℕ) :
    ℤ) = _
  rw [hv]

/-- An `E`-linear element of `GL_{m+1}(F)` lies in `I_{α^e} = J0 F (blkOf α^e)` exactly when its
coordinates lie in the standard parahoric subgroup `J0 E (blkOf α')` of `GL_{n'}(E)`. -/
theorem mem_J0_repeatShape_iff (g : subfieldCommutant F E (m + 1)) :
    (g : GL (Fin (m + 1)) F) ∈ J0 F (blkOf (αe)) ↔
      commutantCoordinates φ hφ 𝓛e hE g ∈ J0 E (blkOf (commutantShape φ hφ 𝓛e hE)) := by
  rw [← toLin_mem_unitFiltration_zero_compositionChain_iff hϖ]
  exact toLin_mem_unitFiltration_zero_iff φ hφ 𝓛e hE g

end Composition

end SubfieldCommutantParahoric

section Summary

open SubfieldCommutantParahoric

/-- The parahoric subgroup of the group `G'` of `E`-linear elements of `GL_n(F)`, for a finite
extension `E/F` of non-archimedean local fields whose integer ring `𝒪[E]` is identified by `φ`
with the integral closure of `𝒪[F]` in `E` (Waldspurger VI 3–VI 4).

1. For an `𝒪[F]`-lattice chain `𝓛` in `F^n` normalized by `E^×` there are an isomorphism
   `θ : G' ≃* GL_{n'}(E)`, `n' = dim_E F^n`, and a block shape `α'` of `n'` such that `α'` has
   `t'` blocks with `t' e = period 𝓛` (`e` the ramification index of `E/F`), the layer
   `t' - 1 - i` of `𝓛` has `q^{f α'_i}` elements (`q` the residue cardinality of `F`, `f` the
   residue degree of `E/F`), an element of `G'` lies in the unit group of `𝓛` exactly when its
   image under `θ` lies in `J0 E (blkOf α')`, `det_F = N_{E/F} ∘ det_E ∘ θ` on `G'`, and `θ g` is
   the matrix of the `E`-linear map `g` in some `E`-basis `B` of `F^n`
   (`Matrix.toLin B B (θ g) = subfieldLinearMap g`).
2. For the composition chain of `α^e` (`α` a block shape of `s`, `e s = m + 1`), normalized by
   `E^×`, the shape `α'` has as many blocks as `α`, `f α'_i = α_i` for every block, and an element
   of `G'` lies in `I_{α^e} = J0 F (blkOf α^e)` exactly when its image under `θ` lies in
   `J0 E (blkOf α')`; again `det_F = N_{E/F} ∘ det_E ∘ θ`, and `θ g` is the matrix of `g` in
   some `E`-basis of `F^n`. -/
def SubfieldCommutantParahoricStatement : Prop :=
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [ValuativeRel E]
      [TopologicalSpace E] [IsNonarchimedeanLocalField E] (φ : subfieldIntegers F E ≃+* 𝒪[E]),
      (∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a) →
      ∀ (n : ℕ) [Module E (Fin n → F)] [IsScalarTower F E (Fin n → F)]
        (𝓛 : LatticeChain 𝒪[F] F (Fin n → F)),
      (∀ a : Eˣ, subfieldUnits F E (Fin n → F) a ∈ 𝓛.stabilizer) →
      ∃ (θ : subfieldCommutant F E n ≃* GL (Fin (Module.finrank E (Fin n → F))) E)
        (α' : BlockShape (Module.finrank E (Fin n → F))),
        (α'.length : ℤ) * (subfieldRamificationIndex F E : ℤ) = 𝓛.period ∧
        (∀ i : Fin α'.length, Nat.card (𝓛.Layer ((α'.length - 1 - (i : ℕ) : ℕ) : ℤ)) =
          Nat.card 𝓀[F] ^ (subfieldResidueDegree F E * α'.size i)) ∧
        (∀ g : subfieldCommutant F E n,
          Matrix.GeneralLinearGroup.toLin (g : GL (Fin n) F) ∈ 𝓛.unitFiltration 0 ↔
            θ g ∈ J0 E (blkOf α')) ∧
        (∀ g : subfieldCommutant F E n, Matrix.GeneralLinearGroup.det (g : GL (Fin n) F) =
          Units.map (Algebra.norm F : E →* F) (Matrix.GeneralLinearGroup.det (θ g))) ∧
        ∃ B : Module.Basis (Fin (Module.finrank E (Fin n → F))) E (Fin n → F),
          ∀ g : subfieldCommutant F E n,
            Matrix.toLin B B (θ g : Matrix _ _ E) = subfieldLinearMap g) ∧
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E] [ValuativeRel E]
      [TopologicalSpace E] [IsNonarchimedeanLocalField E] (φ : subfieldIntegers F E ≃+* 𝒪[E]),
      (∀ a, algebraMap 𝒪[E] E (φ a) = algebraMap _ E a) →
      ∀ (ϖ : 𝒪[F]) (hϖ : Irreducible ϖ) (m : ℕ) [Module E (Fin (m + 1) → F)]
        [IsScalarTower F E (Fin (m + 1) → F)] (s : ℕ) (α : BlockShape s)
        (hN : subfieldRamificationIndex F E * s = m + 1),
      (∀ a : Eˣ, subfieldUnits F E (Fin (m + 1) → F) a ∈
        (compositionChain hϖ (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)).stabilizer) →
      ∃ (θ : subfieldCommutant F E (m + 1) ≃* GL (Fin (Module.finrank E (Fin (m + 1) → F))) E)
        (α' : BlockShape (Module.finrank E (Fin (m + 1) → F))),
        α'.length = α.length ∧
        (∀ (i : Fin α'.length) (j : Fin α.length), (i : ℕ) = j →
          subfieldResidueDegree F E * α'.size i = α.size j) ∧
        (∀ g : subfieldCommutant F E (m + 1),
          (g : GL (Fin (m + 1)) F) ∈
              J0 F (blkOf (repeatShape α (subfieldRamificationIndex F E) (m + 1) hN)) ↔
            θ g ∈ J0 E (blkOf α')) ∧
        (∀ g : subfieldCommutant F E (m + 1),
          Matrix.GeneralLinearGroup.det (g : GL (Fin (m + 1)) F) =
            Units.map (Algebra.norm F : E →* F) (Matrix.GeneralLinearGroup.det (θ g))) ∧
        ∃ B : Module.Basis (Fin (Module.finrank E (Fin (m + 1) → F))) E (Fin (m + 1) → F),
          ∀ g : subfieldCommutant F E (m + 1),
            Matrix.toLin B B (θ g : Matrix _ _ E) = subfieldLinearMap g)

theorem subfieldCommutantParahoric : SubfieldCommutantParahoricStatement.{u, v} := by
  refine ⟨?_, ?_⟩
  · intro F _ _ _ _ E _ _ _ _ _ _ φ hφ n _ _ 𝓛 hE
    exact ⟨commutantCoordinates φ hφ 𝓛 hE, commutantShape φ hφ 𝓛 hE,
      length_commutantShape_mul φ hφ 𝓛 hE, natCard_layer_commutantShape φ hφ 𝓛 hE,
      toLin_mem_unitFiltration_zero_iff φ hφ 𝓛 hE, det_eq_map_norm_det φ hφ 𝓛 hE,
      exists_basis_toLin_commutantCoordinates φ hφ 𝓛 hE⟩
  · intro F _ _ _ _ E _ _ _ _ _ _ φ hφ ϖ hϖ m _ _ s α hN hE
    exact ⟨commutantCoordinates φ hφ _ hE, commutantShape φ hφ _ hE,
      length_commutantShape_repeatShape φ hφ hϖ α hN hE,
      residueDegree_mul_commutantShape_size φ hφ hϖ α hN hE,
      mem_J0_repeatShape_iff φ hφ hϖ α hN hE, det_eq_map_norm_det φ hφ _ hE,
      exists_basis_toLin_commutantCoordinates φ hφ _ hE⟩

end Summary

end Langlands.BaseChange
