import Langlands.Global.GeneralLinearResidualDatumPermutationOperator
import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Global.AdelicIntertwiningInvertedRootStatement

/-! # Inverted roots and block gaps for permutation operators -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField TensorProduct
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear (BlockShape permutationInversions mem_permutationInversions_iff
  permutationInversions_adjacentSwap)
open GeneralLinearStandardFamily StandardParabolicFamily Aubert.General.RationalPointFamily

variable {n : ℕ} (B : BlockShape n)

/-- An inverted pair of coordinates of a block permutation belongs to an
inverted pair of distinct blocks. -/
theorem block_inversion_of_coordinate_inversion (w : Equiv.Perm (Fin B.length))
    {r t : Fin n} (hrt : r < t) (hw : B.blockPermutation w.symm t < B.blockPermutation w.symm r) :
    (B.coordinateBlock r, B.coordinateBlock t) ∈ permutationInversions B.length w := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective t
  obtain ⟨i, rfl⟩ := w.symm.surjective i
  obtain ⟨j, rfl⟩ := w.symm.surjective j
  change B.index (w.symm i) a < B.index (w.symm j) b at hrt
  change B.blockPermutation w.symm (B.index (w.symm j) b) <
    B.blockPermutation w.symm (B.index (w.symm i) a) at hw
  rw [BlockShape.blockPermutation_index, BlockShape.blockPermutation_index] at hw
  have hji : j < i := by
    rcases lt_trichotomy j i with h | h | h
    · exact h
    · subst j
      exact False.elim (hw.asymm (Geometric.index_strictMono (B.permute w.symm) i
        ((Geometric.index_strictMono B _).lt_iff_lt.mp hrt)))
    · exact False.elim (hw.asymm ((B.permute w.symm).index_lt_index_of_block_lt h a b))
  have h : w.symm i < w.symm j :=
    lt_of_le_of_ne (le_of_not_gt fun h => hrt.asymm (B.index_lt_index_of_block_lt h b a))
      (fun h => hji.ne (w.symm.injective h.symm))
  simpa only [mem_permutationInversions_iff, BlockShape.coordinateBlock,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply] using And.intro h hji

variable (F : Type) [Field F] [NumberField F]
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : ∀ I, Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  fun I => ((fam).rootPresentation I).mono_groupHom_f

omit [NumberField F] in
private theorem perm_root (p : Equiv.Perm (Fin n)) {r t : Fin n} (hrt : r ≠ t) :
    permutationAction (Fin n) F p ((rootDatum (Fin n) F).root ⟨(r, t), hrt⟩) =
      (rootDatum (Fin n) F).root ⟨(p r, p t), p.injective.ne hrt⟩ := by
  apply (characterCoordEquiv (Fin n) F).injective
  funext k
  rw [characterCoordEquiv_permutationAction]
  simp only [characterCoordEquiv_rootDatum_root, rootCoord, Pi.sub_apply,
    Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq]

/-- Inverted-root regularity of the determinant parameter for the standard
block permutation representative. -/
def datumInvertedRegular (w : Equiv.Perm (Fin B.length)) (R : ℝ) (s : Fin B.length → ℂ) : Prop :=
  (fam).IsInvertedRootRegular J (datumBlockNormalizer B F w.symm) R (datumBlockParameter F B s)

omit [NumberField F] in
private theorem torusRestrictReal_datumBlockParameter (s : Fin B.length → ℂ) :
    (fam).torusRestrictReal J (parameterRealPart F ((fam).P J) (datumBlockParameter F B s)) =
      ∑ i, (s i).re ⊗ₜ[ℤ] diagonalBlockCharacter F B i := by
  rw [datumBlockParameter_eq_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [parameterRealPart_tmul]; rfl

variable (n) in
/-- A single bound for a fixed rank works for every shape and every
permutation, and only gaps at inversions enter the hypothesis. -/
theorem exists_invertedGap (R : ℝ) :
    ∃ A : ℝ, ∀ (B : BlockShape n) (w : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ p ∈ permutationInversions B.length w, A < (s p.1).re - (s p.2).re) →
        datumInvertedRegular B F w R s := by
  have hfin := (fam).maximalSplit.isSplitSubtorus.1.finite_positiveRelativeRoots (fam).i (fam).ν
  obtain ⟨A, hA⟩ := (hfin.image fun β => R / diagonalRootScale F (fam).torusForm β).bddAbove
  refine ⟨A, fun B w s hs => ?_⟩
  rintro _ ⟨_, χ, hχ, rfl, hinv⟩
  have hpos := mem_positiveRelativeRoots_diagonalTorus_iff F _
    (Aubert.General.RationalPointFamily.GL.upperCocharacter_strictAnti F n)
  obtain ⟨r, t, hrt, rfl⟩ := (hpos χ).mp hχ
  let p := B.blockPermutation w.symm
  have hpt : p t < p r := by
    refine lt_of_le_of_ne (le_of_not_gt fun h => hinv ?_) (p.injective.ne hrt.ne')
    rw [schemeWeylCharacterAction_mk]
    change weylAction (diagonalTorus (Fin n) 𝕜) (permNormalizer F p) _ ∈ _
    rw [weylAction_permNormalizer, perm_root]
    exact (hpos _).mpr ⟨p r, p t, h, rfl⟩
  have hp := diagonalRootScale_pos F (fam).torusForm hrt.ne (fam).isWeylInvariantInnerProduct_torusForm
  rw [(fam).realRootFunctional_eq, torusRestrictReal_datumBlockParameter]
  erw [diagonalForm_blocks_root F (fam).torusForm hrt.ne
    (fam).isWeylInvariantInnerProduct_torusForm B (fun j => (s j).re)]
  exact (div_lt_iff₀ hp).mp ((hA ⟨_, hχ, rfl⟩).trans_lt
    (hs _ (block_inversion_of_coordinate_inversion B w hrt hpt)))

/-- For a single adjacent swap, one real gap suffices irrespective of the
order or sizes of the other parameters. -/
theorem exists_adjacentInvertedGap {i j : Fin B.length} (hij : i.val + 1 = j.val) (R : ℝ) :
    ∃ A : ℝ, ∀ s : Fin B.length → ℂ, A < (s i).re - (s j).re →
      datumInvertedRegular B F (Equiv.swap i j) R s := by
  obtain ⟨A, ha⟩ := exists_invertedGap (n := n) (F := F) R
  refine ⟨A, fun s hs => ha B _ s ?_⟩
  intro p hp
  rw [permutationInversions_adjacentSwap hij, Finset.mem_singleton] at hp
  subst p
  exact hs

end Langlands.Global.GeneralLinearResidual
