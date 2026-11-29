import Langlands.BushnellKutzko.SplitTypeJacquet.FiniteMackey
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardType

/-! # Intertwiners of a separated standard type inside `GL_n(𝔬_F)`

Let `E` be a Harish–Chandra datum over the residue field of a nonarchimedean local field `F`
whose labels are separated by a cut `j`. An element `y` of `GL_n(𝔬_F)` that intertwines the
standard type `stdType E` with itself lies in the unit group of the coarse two-block order
(`mem_J0_coarse_of_intertwines`), and every element of that unit group is a product `l d u` with
`l` and `u` in the unit group `J0 F (blkOf E.shape)` of the standard order and `d` coarse block
diagonal (`coarse_decomposition`). -/

noncomputable section

open ValuativeRel Matrix Langlands.GeneralLinear Langlands.FiniteGeneralLinear

namespace Langlands.BushnellKutzko.SplitTypeJacquet

universe uF

section Coarsening

variable {F : Type uF} [Field F] [ValuativeRel F] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `blk'` weakly increases wherever `blk` strictly increases, then `J1 F blk'` lies in
`J0 F blk`. -/
theorem J1_le_J0_of_coarsening {blk blk' : ι → ℕ}
    (h : ∀ p q, blk q < blk p → blk' q ≤ blk' p) : J1 F blk' ≤ J0 F blk := by
  have key : ∀ g : GL ι F, g ∈ J1 F blk' → InOrd blk (g : Matrix ι ι F) := by
    intro g hg p q
    refine ⟨(hg.1.1 p q).1, fun hpq => ?_⟩
    have hne : p ≠ q := fun e => by subst e; exact lt_irrefl _ hpq
    have h1 := (hg.2 p q).2 (h p q hpq)
    simpa [Matrix.sub_apply, Matrix.one_apply_ne hne] using h1
  intro g hg
  exact ⟨key g hg, key g⁻¹ ((J1 F blk').inv_mem hg)⟩

theorem coarseBlock_le_of_blkOf_lt {n : ℕ} (B : BlockShape n) (j : ℕ) {p q : Fin n}
    (h : blkOf B q < blkOf B p) : coarseBlock B j q ≤ coarseBlock B j p := by
  unfold coarseBlock InFirst
  simp only [blkOf] at h
  split_ifs <;> omega

/-- **Coarse decomposition.** An element of the unit group of the coarse two-block order of a
block shape `B` and a cut `j` is `l * d * u` with `l`, `u` in `J0 F (blkOf B)` and `d` in the same
coarse unit group and coarse block diagonal. -/
theorem coarse_decomposition {n : ℕ} {B : BlockShape n} {j : ℕ} {y : GL (Fin n) F}
    (hy : y ∈ J0 F (coarseBlock B j)) :
    ∃ l ∈ J0 F (blkOf B), ∃ d ∈ J0 F (coarseBlock B j) ⊓ coarseM F (coarseBlock B j) 1,
      ∃ u ∈ J0 F (blkOf B), y = l * d * u := by
  obtain ⟨l, hl, d, hd, u, hu, hy'⟩ := coarse_factor (j := 1) hy
  have hle := J1_le_J0_of_coarsening (F := F) (blk := blkOf B) (blk' := coarseBlock B j)
    fun p q hpq => coarseBlock_le_of_blkOf_lt B j hpq
  exact ⟨l, hle hl.1, d, hd, u, hle hu.1, hy'⟩

end Coarsening

section Intertwining

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An integral matrix whose reduction is block upper triangular for `blk` lies in the unit group
of the standard order of `blk`. -/
theorem mem_J0_of_red_blockTriangular (blk : Fin (m + 1) → ℕ) (g : Kint F m)
    (h : Matrix.BlockTriangular ((red F m g : GeneralLinear (m + 1) 𝓀[F]) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) blk) :
    (g : GL (Fin (m + 1)) F) ∈ J0 F blk := by
  have key : ∀ g : Kint F m, Matrix.BlockTriangular ((red F m g : GeneralLinear (m + 1) 𝓀[F]) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) blk →
      InOrd blk ((g : GL (Fin (m + 1)) F) : Matrix _ _ F) := by
    intro g hg a b
    refine ⟨((mem_Kint_iff _).mp g.2).1 a b, fun hab => ?_⟩
    rw [← red_apply_eq_zero_iff]
    exact hg hab
  refine ⟨key g h, ?_⟩
  have hinv : Matrix.BlockTriangular ((red F m g⁻¹ : GeneralLinear (m + 1) 𝓀[F]) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) 𝓀[F]) blk := by
    rw [map_inv, Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular h
  simpa using key g⁻¹ hinv

/-- **Intertwiners of a separated standard type.** Suppose no block among the first `j` of `E`
carries the label of a later block. Let `y ∈ GL_n(𝔬_F)` and let `T` be a nonzero linear
endomorphism of the Levi tensor with `T ∘ stdType E x = stdType E (y x y⁻¹) ∘ T` for every `x` in
`J0 F (blkOf E.shape)` with `y x y⁻¹` in the same group. Then `y` lies in the unit group of the
coarse two-block order of the cut `j`. -/
theorem mem_J0_coarse_of_intertwines (E : HarishChandraDatum (m + 1) 𝓀[F]) (j : ℕ)
    (hdisj : ∀ i i' : Fin E.shape.length, (i : ℕ) < j → j ≤ (i' : ℕ) →
      E.blockLabel i ≠ E.blockLabel i')
    {y : GL (Fin (m + 1)) F} (hy : y ∈ Kint F m) (T : E.leviRep →ₗ[ℂ] E.leviRep) (hT0 : T ≠ 0)
    (hT : ∀ (x : J0 F (blkOf E.shape)) (hx : y * (x : GL (Fin (m + 1)) F) * y⁻¹ ∈
      J0 F (blkOf E.shape)) (v : E.leviRep), T (stdType E x v) = stdType E ⟨_, hx⟩ (T v)) :
    y ∈ J0 F (coarseBlock E.shape j) := by
  let yK : Kint F m := ⟨y, hy⟩
  have hfin := blockTriangular_inv_of_intertwines E j hdisj (red F m yK) T hT0 (by
    intro q hq v
    let xK : Kint F m := IntegralReduction.lift (ValuativeRel.valuation F).integer m
      (q : GeneralLinear (m + 1) 𝓀[F])
    have hxred : red F m xK = q :=
      IntegralReduction.reduction_lift (ValuativeRel.valuation F).integer m _
    have hx : (xK : GL (Fin (m + 1)) F) ∈ J0 F (blkOf E.shape) := by
      rw [← red_mem_parabolic_iff, hxred]
      exact q.2
    have hconjK : y * (xK : GL (Fin (m + 1)) F) * y⁻¹ ∈ Kint F m :=
      (Kint F m).mul_mem ((Kint F m).mul_mem hy xK.2) ((Kint F m).inv_mem hy)
    have hconjred : red F m ⟨_, hconjK⟩ = red F m yK * (q : GeneralLinear (m + 1) 𝓀[F]) *
        (red F m yK)⁻¹ := by
      rw [← hxred, ← map_inv, ← map_mul, ← map_mul]
      rfl
    have hconj : y * (xK : GL (Fin (m + 1)) F) * y⁻¹ ∈ J0 F (blkOf E.shape) := by
      rw [← red_mem_parabolic_iff (g := ⟨_, hconjK⟩), hconjred]
      exact hq
    have h1 : redJ0 E.shape ⟨_, hx⟩ = q := Subtype.ext hxred
    have h2 : redJ0 E.shape ⟨_, hconj⟩ = ⟨_, hq⟩ := Subtype.ext hconjred
    have h := hT ⟨_, hx⟩ hconj v
    change T (parabolicRep E (redJ0 E.shape ⟨_, hx⟩) v) =
      parabolicRep E (redJ0 E.shape ⟨_, hconj⟩) (T v) at h
    rw [h1, h2] at h
    exact h)
  have hinv := mem_J0_of_red_blockTriangular (coarseBlock E.shape j) yK⁻¹ (by
    rw [map_inv]
    exact hfin)
  have := (J0 F (coarseBlock E.shape j)).inv_mem hinv
  simpa using this

end Intertwining

end Langlands.BushnellKutzko.SplitTypeJacquet
