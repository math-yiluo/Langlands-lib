import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Jacquet.IwahoriContractionClosedEmbedding
import Langlands.Group.GL.LocalFieldTopology

/-! # Iwahori contraction at elements diagonalized over an extension field

Let `φ : F → E` be a closed embedding of nonarchimedean local fields and `B` a block shape
of `m + 1`. If `g ∈ GL_{m+1}(F)` becomes, after applying `φ` and conjugating by an element
`h` of the block Levi over `E`, a diagonal matrix whose entry valuations are constant on
each block of `B` and strictly increase from one block to the next, then `GL_{m+1}(F)` has
arbitrarily small compact open subgroups satisfying the Iwahori factorization and
contraction conditions of `IsIwahoriContraction` at `g`, relative to the block radical, the
block Levi and the opposite block radical over `F`.  See the paired Markdown.
-/

noncomputable section

namespace Langlands.GeneralLinear.BlockShape

variable {n : ℕ} (B : BlockShape n) {R S : Type*} [CommRing R] [CommRing S]

/-- Membership in the block Levi is vanishing off the diagonal blocks. -/
theorem mem_leviSubgroup_iff_apply_eq_zero (g : GeneralLinear n R) :
    g ∈ B.leviSubgroup R ↔
      ∀ x z : Fin n, B.coordinateBlock x ≠ B.coordinateBlock z → g x z = 0 :=
  ⟨fun hg _ _ h => B.apply_eq_zero_of_mem_leviSubgroup hg h,
    B.mem_leviSubgroup_of_apply_eq_zero⟩

variable {φ : R →+* S}

/-- An injective coefficient map detects the block upper parabolic. -/
theorem map_mem_parabolic_iff (hφ : Function.Injective φ) (g : GeneralLinear n R) :
    Matrix.GeneralLinearGroup.map φ g ∈ B.parabolic S ↔ g ∈ B.parabolic R := by
  simp only [mem_parabolic_iff, Matrix.GeneralLinearGroup.map_apply, map_eq_zero_iff φ hφ]

/-- An injective coefficient map detects the opposite block parabolic. -/
theorem map_mem_oppositeParabolic_iff (hφ : Function.Injective φ) (g : GeneralLinear n R) :
    Matrix.GeneralLinearGroup.map φ g ∈ B.oppositeParabolic S ↔ g ∈ B.oppositeParabolic R := by
  simp only [mem_oppositeParabolic_iff, Matrix.GeneralLinearGroup.map_apply,
    map_eq_zero_iff φ hφ]

/-- An injective coefficient map detects identity diagonal blocks. -/
private theorem map_diagonalBlocks_iff (hφ : Function.Injective φ) (g : GeneralLinear n R) :
    (∀ (i : Fin B.length) (a b : Fin (B.size i)),
      Matrix.GeneralLinearGroup.map φ g (B.index i a) (B.index i b) =
        if a = b then 1 else 0) ↔
    (∀ (i : Fin B.length) (a b : Fin (B.size i)),
      g (B.index i a) (B.index i b) = if a = b then 1 else 0) := by
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  rw [Matrix.GeneralLinearGroup.map_apply]
  split_ifs
  · exact map_eq_one_iff φ hφ
  · exact map_eq_zero_iff φ hφ

/-- An injective coefficient map detects the block radical. -/
theorem map_mem_unipotentSubgroup_iff (hφ : Function.Injective φ) (g : GeneralLinear n R) :
    Matrix.GeneralLinearGroup.map φ g ∈ B.unipotentSubgroup S ↔ g ∈ B.unipotentSubgroup R := by
  rw [mem_unipotentSubgroup_iff, mem_unipotentSubgroup_iff, B.map_mem_parabolic_iff hφ,
    B.map_diagonalBlocks_iff hφ]

/-- An injective coefficient map detects the opposite block radical. -/
theorem map_mem_oppositeUnipotentSubgroup_iff (hφ : Function.Injective φ)
    (g : GeneralLinear n R) :
    Matrix.GeneralLinearGroup.map φ g ∈ B.oppositeUnipotentSubgroup S ↔
      g ∈ B.oppositeUnipotentSubgroup R := by
  rw [mem_oppositeUnipotentSubgroup_iff, mem_oppositeUnipotentSubgroup_iff,
    B.map_mem_oppositeParabolic_iff hφ, B.map_diagonalBlocks_iff hφ]

/-- An injective coefficient map detects the block Levi. -/
theorem map_mem_leviSubgroup_iff (hφ : Function.Injective φ) (g : GeneralLinear n R) :
    Matrix.GeneralLinearGroup.map φ g ∈ B.leviSubgroup S ↔ g ∈ B.leviSubgroup R := by
  simp only [mem_leviSubgroup_iff_apply_eq_zero, Matrix.GeneralLinearGroup.map_apply,
    map_eq_zero_iff φ hφ]

end Langlands.GeneralLinear.BlockShape

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.Conductor Filter Topology

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

/-- If `h⁻¹ φ(g) h` is diagonal for a closed embedding `φ : F → E` of nonarchimedean local
fields and an element `h` of the block Levi over `E`, with entry valuations constant on each
block and strictly increasing from block to block, then every identity neighborhood of
`GL_{m+1}(F)` contains a compact open subgroup satisfying the Iwahori factorization and
contraction conditions at `g` relative to the block radical, the block Levi and the opposite
block radical over `F`. -/
theorem exists_iwahoriContraction_of_conj_diagonal (φ : F →+* E) (hφ : IsClosedEmbedding φ)
    {m : ℕ} (B : BlockShape (m + 1)) (g : GeneralLinear (m + 1) F)
    {h : GeneralLinear (m + 1) E} (hh : h ∈ B.leviSubgroup E) (d : Fin (m + 1) → Eˣ)
    (hd : h⁻¹ * Matrix.GeneralLinearGroup.map φ g * h = Iwasawa.diagonalUnits d)
    (hblock : ∀ x z, B.coordinateBlock x = B.coordinateBlock z →
      ValuativeRel.valuation E (d x : E) = ValuativeRel.valuation E (d z : E))
    (hlt : ∀ x z, B.coordinateBlock x < B.coordinateBlock z →
      ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E))
    {U : Set (GeneralLinear (m + 1) F)} (hU : U ∈ 𝓝 (1 : GeneralLinear (m + 1) F)) :
    ∃ L : OpenSubgroup (GeneralLinear (m + 1) F),
      IsCompact (L : Set (GeneralLinear (m + 1) F)) ∧
      (L : Set (GeneralLinear (m + 1) F)) ⊆ U ∧
      IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
        (B.oppositeUnipotentSubgroup F) g := by
  have := LocalFieldTopology.t2Space F
  let f : GeneralLinear (m + 1) F →* GeneralLinear (m + 1) E :=
    (MulAut.conj h⁻¹).toMonoidHom.comp (Matrix.GeneralLinearGroup.map φ)
  have hf_apply : ∀ x, f x = h⁻¹ * Matrix.GeneralLinearGroup.map φ x * h := fun x => by
    simp only [f, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv]
  have hf : IsClosedEmbedding f := by
    have hmap : IsClosedEmbedding
        (Matrix.GeneralLinearGroup.map (n := Fin (m + 1)) φ) := hφ.generalLinearGroup_map
    have hc := (Homeomorph.mulRight h).isClosedEmbedding.comp
      ((Homeomorph.mulLeft h⁻¹).isClosedEmbedding.comp hmap)
    convert hc using 1
    funext x
    rw [hf_apply]
    rfl
  have hinj : Function.Injective φ := hφ.injective
  have hN : (B.unipotentSubgroup E).comap f = B.unipotentSubgroup F := by
    ext x
    rw [Subgroup.mem_comap, hf_apply, ← (Subgroup.mem_normalizer_iff''.mp
      (B.leviSubgroup_le_normalizer_unipotentSubgroup E hh) _),
      B.map_mem_unipotentSubgroup_iff hinj]
  have hNbar : (B.oppositeUnipotentSubgroup E).comap f = B.oppositeUnipotentSubgroup F := by
    ext x
    rw [Subgroup.mem_comap, hf_apply, ← (Subgroup.mem_normalizer_iff''.mp
      (B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup E hh) _),
      B.map_mem_oppositeUnipotentSubgroup_iff hinj]
  have hM : (B.leviSubgroup E).comap f = B.leviSubgroup F := by
    ext x
    rw [Subgroup.mem_comap, hf_apply, ← B.map_mem_leviSubgroup_iff hinj x]
    constructor
    · intro hx
      have hx' := (B.leviSubgroup E).mul_mem ((B.leviSubgroup E).mul_mem hh hx)
        ((B.leviSubgroup E).inv_mem hh)
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hx'
    · intro hx
      exact (B.leviSubgroup E).mul_mem
        ((B.leviSubgroup E).mul_mem ((B.leviSubgroup E).inv_mem hh) hx) hh
  have hfg : f g = Iwasawa.diagonalUnits d := (hf_apply g).trans hd
  have key := iwahoriContractionClosedEmbedding f hf (B.unipotentSubgroup E)
    (B.leviSubgroup E) (B.oppositeUnipotentSubgroup E) g (B.iwahoriProduct_injective E ⊤)
    ?_ ?_ U hU
  · rw [hN, hM, hNbar] at key
    exact key
  · rw [hN, hM, hNbar]
    exact ⟨principalLevelOpenSubgroup F m 1,
      BlockShape.principalLevelSubgroup_iwahoriProduct_bijective F m B 1 one_pos⟩
  · intro W hW
    obtain ⟨a, ha, haW⟩ := exists_pos_principalLevelOpenSubgroup_subset (k := E) m hW
    refine ⟨principalLevelOpenSubgroup E m a, isCompact_principalLevelOpenSubgroup E m a,
      haW, ?_⟩
    rw [hfg]
    exact diagonalUnits_isIwahoriContraction B d hblock hlt ha

/-- Let `φ : F → E` be a ring homomorphism of nonarchimedean local fields that is a closed
embedding, `B` a block shape of `m + 1`, `g ∈ GL_{m+1}(F)`, `h` in the block Levi of
`GL_{m+1}(E)` and `d₀, …, d_m ∈ Eˣ` with `h⁻¹ φ(g) h = diag(d₀, …, d_m)`. If the
valuations of the `d_x` are constant on each block and strictly increase from each block to
every later block, then every neighborhood of `1` in `GL_{m+1}(F)` contains a compact open
subgroup satisfying `IsIwahoriContraction` at `g` relative to the upper block radical, the
block Levi and the opposite block radical over `F`. -/
def SplitIwahoriContractionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (φ : F →+* E), IsClosedEmbedding φ →
    ∀ {m : ℕ} (B : BlockShape (m + 1)) (g : GeneralLinear (m + 1) F)
      (h : GeneralLinear (m + 1) E) (d : Fin (m + 1) → Eˣ), h ∈ B.leviSubgroup E →
      h⁻¹ * Matrix.GeneralLinearGroup.map φ g * h = Iwasawa.diagonalUnits d →
      (∀ x z, B.coordinateBlock x = B.coordinateBlock z →
        ValuativeRel.valuation E (d x : E) = ValuativeRel.valuation E (d z : E)) →
      (∀ x z, B.coordinateBlock x < B.coordinateBlock z →
        ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E)) →
      ∀ U ∈ 𝓝 (1 : GeneralLinear (m + 1) F), ∃ L : OpenSubgroup (GeneralLinear (m + 1) F),
        IsCompact (L : Set (GeneralLinear (m + 1) F)) ∧
        (L : Set (GeneralLinear (m + 1) F)) ⊆ U ∧
        IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
          (B.oppositeUnipotentSubgroup F) g

/-- Elements diagonalized over an extension field with block-ordered valuations have
arbitrarily small adapted compact open subgroups over the base field. -/
theorem splitIwahoriContraction : SplitIwahoriContractionStatement.{u, v} := by
  intro F _ _ _ _ E _ _ _ _ φ hφ m B g h d hh hd hblock hlt U hU
  exact exists_iwahoriContraction_of_conj_diagonal φ hφ B g hh d hd hblock hlt hU

end Langlands.Jacquet
