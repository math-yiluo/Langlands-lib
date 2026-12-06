import Langlands.BaseChange.ParahoricBlockReduction
import Langlands.BaseChange.RotatedBlockParahoric
import Langlands.BaseChange.CyclicTwistedSubgroupSum
import Langlands.BaseChange.ParabolicIntersectionPermutation
import Langlands.BaseChange.SubfieldOrbitalDescent
import Langlands.BushnellKutzko.SplitTypeJacquet.StandardJacquet
import Langlands.HarmonicAnalysis.Distribution.Basic

/-! # Waldspurger's lemma V 7 for exponents prime to `e`

Let `m + 1 = e s`, `α` a block shape of `s`, `d` a natural number prime to `e`, `ε` an unramified
character of `F^×` and `D` a distribution on `GL_{m+1}(F)` with `D(f(g · g⁻¹)) = ε(det g) D(f)`.
If `ε(ϖ)^{α_1 + ⋯ + α_i} ≠ 1` for some `i`, then `D` vanishes on the characteristic function of
`ζ^{s d} I_{α^e}`. The proof decomposes that function into cosets of the kernel of the
diagonal-block reduction of `I_{(s)^e}`, compares the sums for `α` and its cyclic rotation `β` by
the twisted subgroup-sum lemma, and uses that conjugation by `ζ^{α_1 + ⋯ + α_i}` carries one
function to the other. See the paired Markdown.
-/

noncomputable section

open Matrix ValuativeRel Langlands.GeneralLinear Langlands.Geometric
open Langlands.BushnellKutzko Langlands.BushnellKutzko.SplitTypeJacquet
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.Distribution

namespace Langlands.BaseChange

universe u

namespace CyclicRotationVanishing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : 𝒪[F]} (hπ : Irreducible π) {m s e : ℕ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element of `GL_{m+1}(𝔬)` has a determinant of valuation one. -/
theorem valuation_det_of_mem_Kint {g : GL (Fin (m + 1)) F} (hg : g ∈ Kint F m) :
    valuation F (Matrix.GeneralLinearGroup.det g : F) = 1 := by
  obtain ⟨k, rfl⟩ := hg
  have hk : IsUnit ((k : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝒪[F]).det) :=
    (Matrix.GeneralLinearGroup.det k).isUnit
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  have h := (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one.mp hk
  rw [← h]
  congr 1
  exact (RingHom.map_det (valuation F).integer.subtype _).symm

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The matrix of `ζ` is `diag(1, …, 1, ϖ)` times the permutation matrix of the rotation. -/
theorem coe_iwahoriRotation_eq :
    (iwahoriRotation hπ m : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
      diagonal (rotationWeight m π) * (finRotate (m + 1)).permMatrix F := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have hact : (iwahoriRotation hπ m).val *ᵥ v = rotationEquiv hπ m v := by
    change (Matrix.mulVecLin (iwahoriRotation hπ m).val) v = _
    rw [← Matrix.GeneralLinearGroup.coe_toLin (iwahoriRotation hπ m),
      toLin_iwahoriRotation, rotationUnit_apply]
  simp only [Matrix.toLin'_apply, hact, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec]
  funext i
  rw [Matrix.mulVec_diagonal, rotationEquiv_apply]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `det ζ = (-1)^m ϖ`. -/
theorem det_iwahoriRotation :
    (iwahoriRotation hπ m : Matrix (Fin (m + 1)) (Fin (m + 1)) F).det = (-1) ^ m * (π : F) := by
  rw [coe_iwahoriRotation_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permutation,
    sign_finRotate]
  unfold rotationWeight
  rw [Fintype.prod_ite_eq']
  push_cast
  ring

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `det ζ = (-1)^m ϖ`, as a unit. -/
theorem det_iwahoriRotation_unit :
    Matrix.GeneralLinearGroup.det (iwahoriRotation hπ m) =
      (-1) ^ m * Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ) := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_iwahoriRotation]
  simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An unramified character takes the same value at `det ζ` and at `ϖ`. -/
theorem character_det_iwahoriRotation (ε : Fˣ →* ℂˣ)
    (hε : ∀ u : Fˣ, valuation F (u : F) = 1 → ε u = 1) :
    ε (Matrix.GeneralLinearGroup.det (iwahoriRotation hπ m)) =
      ε (Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ)) := by
  rw [det_iwahoriRotation_unit, map_mul, map_pow, hε (-1) (by simp), one_pow, one_mul]

/-- A power of the rotation of `Fin (e + 1)` with exponent prime to `e + 1` is conjugate to the
rotation. -/
theorem isConj_finRotate_pow {e d : ℕ} (hd : Nat.Coprime d (e + 1)) :
    IsConj (finRotate (e + 1)) (finRotate (e + 1) ^ d) := by
  rcases e with _ | e
  · have h : finRotate 1 ^ d = finRotate 1 := Equiv.ext fun _ => Subsingleton.elim _ _
    rw [h]
  · have hc : (finRotate (e + 2)).IsCycle := isCycle_finRotate
    have ho : orderOf (finRotate (e + 2)) = e + 2 := by
      rw [hc.orderOf, support_finRotate, Finset.card_univ, Fintype.card_fin]
    have hd' : d.Coprime (orderOf (finRotate (e + 2))) := by rw [ho]; exact hd
    exact hc.isConj (hc.pow_iff.mpr hd') (by rw [Equiv.Perm.support_pow_coprime hd'])

noncomputable local instance instFintypeResidueGL : Fintype (GeneralLinear s 𝓀[F]) :=
  Fintype.ofFinite _

variable (hs : 0 < s) (hN : e * s = m + 1)

/-- The kernel of the block reduction `λ : I_{(s)^e} → GL_s(k)^e`, as a subgroup of
`GL_{m+1}(F)`. -/
def blockKernel : Subgroup (GL (Fin (m + 1)) F) :=
  (blockLeviReduction (F := F) hs hN).ker.map (J0 F (blkOf (blockRepeat hs hN))).subtype

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem blockKernel_le : blockKernel (F := F) hs hN ≤ J0 F (blkOf (blockRepeat hs hN)) := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

/-- The first congruence subgroup of `I_{(s)^e}` lies in the kernel of `λ`. -/
theorem J1_le_blockKernel : J1 F (blkOf (blockRepeat hs hN)) ≤ blockKernel (F := F) hs hN := by
  intro g hg
  have hg0 : g ∈ J0 F (blkOf (blockRepeat hs hN)) := J1_le_J0 hg
  refine ⟨⟨g, hg0⟩, MonoidHom.mem_ker.mpr ?_, rfl⟩
  obtain ⟨u, hu, hue⟩ := red_mem_unipotentSubgroup_of_mem_J1 ⟨g, J0_le_Kint _ hg0⟩ hg
  have hred : redJ0 (blockRepeat hs hN) ⟨g, hg0⟩ = u :=
    Subtype.ext ((coe_redJ0 _ _).trans hue.symm)
  have h1 : (blockRepeat hs hN).leviProjection 𝓀[F] (redJ0 _ ⟨g, hg0⟩) = 1 := by
    rw [hred]
    exact hu
  funext j
  change (blockRepeat hs hN).leviProjection 𝓀[F] (redJ0 _ ⟨g, hg0⟩)
    (blockRepeatIndex hs hN j) = 1
  rw [h1]
  rfl

/-- The kernel of `λ` is an open subgroup. -/
def blockKernelOpen : OpenSubgroup (GL (Fin (m + 1)) F) where
  toSubgroup := blockKernel hs hN
  isOpen' := Subgroup.isOpen_mono (J1_le_blockKernel hs hN)
    (J1Open (F := F) (blkOf (blockRepeat hs hN))).isOpen

include hπ in
theorem isCompact_blockKernel :
    IsCompact ((blockKernelOpen (F := F) hs hN : OpenSubgroup (GL (Fin (m + 1)) F)) :
      Set (GL (Fin (m + 1)) F)) :=
  (SubfieldOrbitalDescent.isCompact_J0 hπ _).of_isClosed_subset
    (blockKernelOpen hs hN).isClosed (blockKernel_le hs hN)

/-- A chosen preimage under `λ`. -/
def pre (q : Fin e → GeneralLinear s 𝓀[F]) : J0 F (blkOf (blockRepeat hs hN)) :=
  (blockLeviReduction_surjective (F := F) hs hN q).choose

theorem pre_spec (q : Fin e → GeneralLinear s 𝓀[F]) :
    blockLeviReduction hs hN (pre (F := F) hs hN q) = q :=
  (blockLeviReduction_surjective (F := F) hs hN q).choose_spec

/-- The characteristic function of `ζ^{s d} w ker(λ)`, for `w ∈ I_{(s)^e}`. -/
def cellIndicator (d : ℕ) (w : J0 F (blkOf (blockRepeat hs hN))) :
    SchwartzBruhat (GL (Fin (m + 1)) F) :=
  Hecke.TestFunction.leftTranslate (iwahoriRotation hπ m ^ (s * d) * (w : GL (Fin (m + 1)) F))
    (Hecke.TestFunction.subgroupIndicator (blockKernelOpen hs hN) (isCompact_blockKernel hπ hs hN))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_blockKernel_cell_iff (d : ℕ) (w : J0 F (blkOf (blockRepeat hs hN)))
    (x : GL (Fin (m + 1)) F) :
    (iwahoriRotation hπ m ^ (s * d) * (w : GL (Fin (m + 1)) F))⁻¹ * x ∈ blockKernel hs hN ↔
      ∃ y : J0 F (blkOf (blockRepeat hs hN)),
        (y : GL (Fin (m + 1)) F) = (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∧
          blockLeviReduction hs hN y = blockLeviReduction hs hN w := by
  constructor
  · rintro ⟨n, hn, hnx⟩
    change (n : GL (Fin (m + 1)) F) = _ at hnx
    refine ⟨w * n, ?_, ?_⟩
    · rw [Subgroup.coe_mul, hnx]
      group
    · rw [map_mul, MonoidHom.mem_ker.mp hn, mul_one]
  · rintro ⟨y, hy, hΛ⟩
    refine ⟨w⁻¹ * y, MonoidHom.mem_ker.mpr ?_, ?_⟩
    · rw [map_mul, map_inv, hΛ, inv_mul_cancel]
    · change ((w⁻¹ * y : J0 F (blkOf (blockRepeat hs hN))) : GL (Fin (m + 1)) F) = _
      rw [Subgroup.coe_mul, Subgroup.coe_inv, hy]
      group

open Classical in
theorem cellIndicator_apply (d : ℕ) (w : J0 F (blkOf (blockRepeat hs hN)))
    (x : GL (Fin (m + 1)) F) :
    cellIndicator hπ hs hN d w x =
      if ∃ y : J0 F (blkOf (blockRepeat hs hN)),
          (y : GL (Fin (m + 1)) F) = (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∧
            blockLeviReduction hs hN y = blockLeviReduction hs hN w then 1 else 0 := by
  rw [cellIndicator, Hecke.TestFunction.leftTranslate_apply,
    Hecke.TestFunction.subgroupIndicator_apply]
  have key := mem_blockKernel_cell_iff hπ hs hN d w x
  by_cases hc : ∃ y : J0 F (blkOf (blockRepeat hs hN)),
      (y : GL (Fin (m + 1)) F) = (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∧
        blockLeviReduction hs hN y = blockLeviReduction hs hN w
  · simp only [hc, ↓reduceIte]
    exact Set.indicator_of_mem (key.mpr hc) _
  · simp only [hc, ↓reduceIte]
    exact Set.indicator_of_notMem (fun h => hc (key.mp h)) _

theorem cellIndicator_congr (d : ℕ) {w w' : J0 F (blkOf (blockRepeat hs hN))}
    (h : blockLeviReduction hs hN w = blockLeviReduction hs hN w') :
    cellIndicator hπ hs hN d w = cellIndicator hπ hs hN d w' := by
  apply Subtype.ext
  funext x
  rw [cellIndicator_apply, cellIndicator_apply, h]

/-- Conjugating `1_{ζ^{sd} w ker(λ)}` by `k⁻¹`, where `k = ζ^{sd} y ζ^{-sd}`, gives
`1_{ζ^{sd} (y w k⁻¹) ker(λ)}`. -/
theorem cellIndicator_conj (d : ℕ) (w y k : J0 F (blkOf (blockRepeat hs hN)))
    (hk : (k : GL (Fin (m + 1)) F) =
      iwahoriRotation hπ m ^ (s * d) * y * (iwahoriRotation hπ m ^ (s * d))⁻¹) :
    Hecke.TestFunction.pullback (conjugationHomeomorph ((k : GL (Fin (m + 1)) F)⁻¹))
        (cellIndicator hπ hs hN d w) =
      cellIndicator hπ hs hN d (y * w * k⁻¹) := by
  classical
  apply Subtype.ext
  funext x
  change cellIndicator hπ hs hN d w ((k : GL (Fin (m + 1)) F)⁻¹ * x *
    (k : GL (Fin (m + 1)) F)⁻¹⁻¹) = cellIndicator hπ hs hN d (y * w * k⁻¹) x
  rw [cellIndicator_apply, cellIndicator_apply]
  have hid : (iwahoriRotation hπ m ^ (s * d))⁻¹ * ((k : GL (Fin (m + 1)) F)⁻¹ * x *
      (k : GL (Fin (m + 1)) F)⁻¹⁻¹) =
      (y : GL (Fin (m + 1)) F)⁻¹ * ((iwahoriRotation hπ m ^ (s * d))⁻¹ * x) * k := by
    rw [hk]
    group
  refine if_congr ?_ rfl rfl
  rw [hid]
  constructor
  · rintro ⟨y', hy', hΛ⟩
    refine ⟨y * y' * k⁻¹, ?_, ?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hy']
      group
    · simp only [map_mul, map_inv, hΛ]
  · rintro ⟨y', hy', hΛ⟩
    refine ⟨y⁻¹ * y' * k, ?_, ?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hy']
    · simp only [map_mul, map_inv, hΛ]
      group

open Classical in
/-- The sum of the cell indicators over the tuples in `P_γ(k)^e`. -/
def shapeSum (d : ℕ) (γ : BlockShape s) : SchwartzBruhat (GL (Fin (m + 1)) F) :=
  ∑ q ∈ Finset.univ.filter
      (fun q : Fin e → GeneralLinear s 𝓀[F] => ∀ j, q j ∈ γ.parabolic 𝓀[F]),
    cellIndicator hπ hs hN d (pre hs hN q)

open Classical in
/-- The sum of the cells over `P_γ(k)^e` is the characteristic function of `ζ^{sd} I_{γ^e}`. -/
theorem shapeSum_apply (d : ℕ) (γ : BlockShape s) (x : GL (Fin (m + 1)) F) :
    shapeSum hπ hs hN d γ x =
      if (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∈ J0 F (blkOf (repeatShape γ e (m + 1) hN))
      then 1 else 0 := by
  have hcoe : shapeSum hπ hs hN d γ x = ∑ q ∈ Finset.univ.filter
      (fun q : Fin e → GeneralLinear s 𝓀[F] => ∀ j, q j ∈ γ.parabolic 𝓀[F]),
        cellIndicator hπ hs hN d (pre hs hN q) x := by
    change (∑ q ∈ Finset.univ.filter
      (fun q : Fin e → GeneralLinear s 𝓀[F] => ∀ j, q j ∈ γ.parabolic 𝓀[F]),
        cellIndicator hπ hs hN d (pre hs hN q) : SchwartzBruhat (GL (Fin (m + 1)) F)).1 x = _
    rw [Submodule.coe_sum, Finset.sum_apply]
  rw [hcoe]
  simp only [cellIndicator_apply, pre_spec]
  by_cases h : (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∈ J0 F (blkOf (blockRepeat hs hN))
  · have hiff : ∀ q, (∃ y : J0 F (blkOf (blockRepeat hs hN)),
        (y : GL (Fin (m + 1)) F) = (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∧
          blockLeviReduction hs hN y = q) ↔ blockLeviReduction hs hN ⟨_, h⟩ = q := by
      intro q
      constructor
      · rintro ⟨y, hy, rfl⟩
        congr 1
        exact Subtype.ext hy.symm
      · intro hq
        exact ⟨⟨_, h⟩, rfl, hq⟩
    simp only [hiff]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact if_congr (mem_J0_repeatShape_iff hs hN γ ⟨_, h⟩).symm rfl rfl
  · have h0 : ∀ q, ¬ ∃ y : J0 F (blkOf (blockRepeat hs hN)),
        (y : GL (Fin (m + 1)) F) = (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∧
          blockLeviReduction hs hN y = q := by
      rintro q ⟨y, hy, -⟩
      exact h (hy ▸ y.2)
    have h1 : (iwahoriRotation hπ m ^ (s * d))⁻¹ * x ∉
        J0 F (blkOf (repeatShape γ e (m + 1) hN)) :=
      fun h' => h (J0_repeatShape_le_blockRepeat hs hN γ h')
    simp only [h0, h1, ↓reduceIte, Finset.sum_const_zero]

end CyclicRotationVanishing

open CyclicRotationVanishing

/-- **Waldspurger's lemma V 7** for exponents prime to `e`. Let `m + 1 = e s`, `α` a block shape
of `s`, `d` prime to `e`, `ε` an unramified character of `F^×`, and `D` a distribution on
`GL_{m+1}(F)` with `D(f(g · g⁻¹)) = ε(det g) D(f)`. If `ε(ϖ)^{α_1 + ⋯ + α_i} ≠ 1` for some `i`,
then `D` vanishes on the characteristic function of `ζ^{sd} I_{α^e}`. -/
def CyclicRotationVanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : 𝒪[F]) (hπ : Irreducible π) (m s e : ℕ) (hN : e * s = m + 1) (α : BlockShape s) (d : ℕ),
    Nat.Coprime d e →
    ∀ ε : Fˣ →* ℂˣ, (∀ u : Fˣ, valuation F (u : F) = 1 → ε u = 1) →
    (∃ i ≤ α.length, (ε (Units.mk0 (π : F) (coe_uniformizer_ne_zero hπ)) : ℂ) ^ α.startN i ≠ 1) →
    ∀ D : Distribution (GL (Fin (m + 1)) F),
      (∀ (g : GL (Fin (m + 1)) F) (f : SchwartzBruhat (GL (Fin (m + 1)) F)),
        D (Hecke.TestFunction.pullback (conjugationHomeomorph g) f) =
          (ε (Matrix.GeneralLinearGroup.det g) : ℂ) * D f) →
    ∀ f : SchwartzBruhat (GL (Fin (m + 1)) F),
      (∀ x, f x = SubfieldOrbitalDescent.rotationCosetIndicator hπ (repeatShape α e (m + 1) hN)
        ((s * d : ℕ) : ℤ) x) →
      D f = 0

theorem cyclicRotationVanishing : CyclicRotationVanishingStatement.{u} := by
  intro F _ _ _ _ π hπ m s e hN α d hd ε hε hεπ D hD f hf
  classical
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  have he : 0 < e := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  let : Fintype (GeneralLinear s 𝓀[F]) := instFintypeResidueGL
  obtain ⟨i, hi, hεi⟩ := hεπ
  set z := iwahoriRotation hπ m with hz
  let Φ : (Fin (e' + 1) → GeneralLinear s 𝓀[F]) → ℂ :=
    fun q => D (cellIndicator hπ hs hN d (pre hs hN q))
  -- invariance of `Φ` under twisted conjugation
  have hΦ : ∀ x q : Fin (e' + 1) → GeneralLinear s 𝓀[F],
      Φ (x⁻¹ * q * fun j => x ((finRotate (e' + 1) ^ d) j)) = Φ q := by
    intro x q
    obtain ⟨y, hy⟩ := blockLeviReduction_surjective (F := F) hs hN x⁻¹
    have hkmem : z ^ (s * d) * (y : GL (Fin (m + 1)) F) * (z ^ (s * d))⁻¹ ∈
        J0 F (blkOf (blockRepeat hs hN)) :=
      (iwahoriRotation_pow_mul_conj_mem_J0_repeatShape_iff hN hπ (wholeShape s hs) d y).mpr y.2
    let k : J0 F (blkOf (blockRepeat hs hN)) := ⟨_, hkmem⟩
    have hk : blockLeviReduction hs hN k =
        fun j => blockLeviReduction hs hN y ((finRotate (e' + 1) ^ d) j) :=
      blockLeviReduction_rotation_pow hs hN hπ d y k rfl
    have hdet : ε (Matrix.GeneralLinearGroup.det ((k : GL (Fin (m + 1)) F)⁻¹)) = 1 :=
      hε _ (valuation_det_of_mem_Kint (J0_le_Kint _ (inv_mem k.2)))
    have h2 := hD ((k : GL (Fin (m + 1)) F)⁻¹) (cellIndicator hπ hs hN d (pre hs hN q))
    rw [cellIndicator_conj hπ hs hN d (pre hs hN q) y k rfl, hdet, Units.val_one, one_mul] at h2
    change D (cellIndicator hπ hs hN d (pre hs hN _)) = D (cellIndicator hπ hs hN d (pre hs hN q))
    rw [← h2]
    congr 1
    apply cellIndicator_congr
    rw [pre_spec, map_mul, map_mul, map_inv, hk, hy, pre_spec]
    congr 1
  have hsum : ∀ γ : BlockShape s, D (shapeSum hπ hs hN d γ) =
      ∑ q ∈ Finset.univ.filter
        (fun q : Fin (e' + 1) → GeneralLinear s 𝓀[F] => ∀ j, q j ∈ γ.parabolic 𝓀[F]), Φ q := by
    intro γ
    rw [shapeSum, map_sum]
  -- the sums over `P_α(k)^e` and `P_β(k)^e` agree
  have hP := parabolicIntersectionPermutation 𝓀[F] s α (rotateShape α i)
    (rotateShape_size_perm α i).symm
  have hαβ : D (shapeSum hπ hs hN d α) = D (shapeSum hπ hs hN d (rotateShape α i)) := by
    rw [hsum, hsum]
    exact cyclicTwistedSubgroupSum (GeneralLinear s 𝓀[F]) e' _ (isConj_finRotate_pow hd) Φ hΦ
      _ _ hP.1 hP.2
  -- `f` is the sum over `P_α(k)^e`
  have hfα : f = shapeSum hπ hs hN d α := by
    apply Subtype.ext
    funext x
    rw [hf, shapeSum_apply]
    unfold SubfieldOrbitalDescent.rotationCosetIndicator
    rw [zpow_natCast]
  -- conjugation by `ζ^a` carries the sum for `α` to the sum for `β`
  have hβ : shapeSum hπ hs hN d (rotateShape α i) =
      Hecke.TestFunction.pullback (conjugationHomeomorph (z ^ α.startN i)⁻¹)
        (shapeSum hπ hs hN d α) := by
    apply Subtype.ext
    funext x
    change shapeSum hπ hs hN d (rotateShape α i) x =
      shapeSum hπ hs hN d α ((z ^ α.startN i)⁻¹ * x * (z ^ α.startN i)⁻¹⁻¹)
    rw [shapeSum_apply, shapeSum_apply]
    have key := (rotatedBlockParahoric F π hπ m s (e' + 1) hN α i hi).2
      ((z ^ (s * d))⁻¹ * ((z ^ α.startN i)⁻¹ * x * (z ^ α.startN i)⁻¹⁻¹))
    have hcomm : z ^ α.startN i * ((z ^ (s * d))⁻¹ *
        ((z ^ α.startN i)⁻¹ * x * (z ^ α.startN i)⁻¹⁻¹)) * (z ^ α.startN i)⁻¹ =
        (z ^ (s * d))⁻¹ * x := by
      group
    rw [← hz, hcomm] at key
    exact if_congr key rfl rfl
  -- conclude
  have h1 : D (shapeSum hπ hs hN d α) =
      (ε (Matrix.GeneralLinearGroup.det (z ^ α.startN i)⁻¹) : ℂ) * D (shapeSum hπ hs hN d α) := by
    rw [← hD, ← hβ, hαβ]
  have hu : (ε (Matrix.GeneralLinearGroup.det (z ^ α.startN i)⁻¹) : ℂ) ≠ 1 := by
    rw [map_inv, map_pow, map_inv, map_pow, hz, character_det_iwahoriRotation hπ ε hε,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact fun h => hεi (inv_eq_one.mp h)
  rw [hfα]
  have h3 : (1 - (ε (Matrix.GeneralLinearGroup.det (z ^ α.startN i)⁻¹) : ℂ)) *
      D (shapeSum hπ hs hN d α) = 0 := by
    rw [sub_mul, one_mul, ← h1, sub_self]
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h).symm hu
  · exact h

end Langlands.BaseChange
