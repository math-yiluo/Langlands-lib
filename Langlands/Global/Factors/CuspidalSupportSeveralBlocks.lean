import Langlands.Automorphic.BlockShapeCuspidalLeviSlice
import Langlands.Global.Factors.CuspidalSupportExistenceProof
import Langlands.Representation.Geometric.BlockShapeCutCounts

/-! # A noncuspidal quotient has a cuspidal support with at least two blocks -/

noncomputable section

universe u

open NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Automorphic

open Langlands.GeneralLinear Langlands.Global

private abbrev singleBlockShape {n : ℕ} (hn : 0 < n) : BlockShape n :=
  ⟨1, fun _ => n, fun _ => hn, by simp⟩

private theorem singleBlockShape_cuts {n : ℕ} (hn : 0 < n) : (singleBlockShape hn).cuts = ∅ :=
  Finset.card_eq_zero.mp ((BlockShape.cuts_card _).trans rfl)

private theorem singleBlockShape_index {n : ℕ} (hn : 0 < n) (c : Fin n) :
    (singleBlockShape hn).index 0 c = c := by
  apply Fin.ext
  simp only [BlockShape.index, BlockShape.indexEquiv, Function.Embedding.coeFn_mk,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  have h : (Finset.univ : Finset (Fin (0 : Fin 1).val)) = ∅ :=
    Finset.univ_eq_empty_iff.mpr ⟨fun i => i.elim0⟩
  rw [h, Finset.sum_empty, zero_add]

private theorem singleBlockShape_leviEmbedding {n : ℕ} (hn : 0 < n) (R : Type u) [CommRing R]
    (m : (singleBlockShape hn).Levi R) :
    (singleBlockShape hn).leviEmbedding R m = m 0 := by
  apply Units.ext
  ext a b
  have h := (singleBlockShape hn).leviEmbedding_apply_same R m 0 a b
  rwa [singleBlockShape_index, singleBlockShape_index] at h

variable (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

local instance severalBlocksRationalAddCommGroup (d : ℕ) :
    AddCommGroup (RationalInvariantFunctions F d) := Submodule.addCommGroup _
local instance severalBlocksContinuousAddCommGroup (d : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F d) := Submodule.addCommGroup _
local instance severalBlocksFiniteSmoothAddCommGroup (d : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F d) := Submodule.addCommGroup _
local instance severalBlocksAffine (d : ℕ) :
    AlgebraicGeometry.IsAffine
      (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin d) (CommRingCat.of F)
local instance severalBlocksSmooth (d : ℕ) :
    AlgebraicGeometry.Smooth
      (GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin d) (CommRingCat.of F)

omit [CompactSpace (AdeleQuotient F)] in
private theorem singleBlockShape_leviSliceFactor {n : ℕ} (hn : 0 < n)
    (f : FiniteSmoothRationalFunctions F n) :
    blockShapeLeviSliceFactor (singleBlockShape hn) F f 1 1 0 = f.val := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change blockShapeConstantTerm (singleBlockShape hn) F f
    ((singleBlockShape hn).leviEmbedding (Adeles F) (Function.update 1 0 x) * 1) = _
  rw [singleBlockShape_leviEmbedding, Function.update_self, mul_one]
  unfold blockShapeConstantTerm
  rw [singleBlockShape_cuts, finiteSmoothBlockConstantTerm_empty,
    (GeneralLinearGroupPoints.adelicEquiv F n).apply_symm_apply]
  rfl

/-- A finite-smooth rational-invariant function on `GL_n(𝔸)` whose normalized standard block
constant terms vanish for every nonempty cut set is cuspidal. -/
theorem isCuspidal_of_finiteSmoothBlockConstantTerm_eq_zero {n : ℕ}
    (f : FiniteSmoothRationalFunctions F n)
    (hf : ∀ t : Finset (Fin (n - 1)), t.Nonempty →
      finiteSmoothBlockConstantTerm F (standardBlockWeight t) f = 0) :
    IsCuspidal F n f.val := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro a b h ha _
    omega
  have h := isCuspidal_blockShapeLeviSliceFactor F (singleBlockShape hn) f
    (fun t ht => hf t (Finset.empty_ssubset.mp (singleBlockShape_cuts hn ▸ ht))) 1 1 0
  rw [singleBlockShape_leviSliceFactor] at h
  exact h

end Langlands.Automorphic

namespace Langlands.Global

open Automorphic GeneralLinear

attribute [local instance] subquotientRationalGroup subquotientContinuousGroup
  subquotientSmoothGroup subquotientFormGroup subquotientStableGroup subquotientRealizationGroup

/-- **Cuspidal support with several blocks.** If no cuspidal vector of the numerator of the
irreducible operator subquotient `Q` of `GL_(r+1)` has nonzero image in `Q`, then `Q` is a
finite induced constituent of cuspidal data with at least two blocks. -/
theorem cuspidalSupportExistence_of_cuspidal_projection_eq_zero (F : Type u) [Field F]
    [NumberField F] [CompactSpace (AdeleQuotient F)] (r : ℕ)
    (Q : IrreducibleOperatorSubquotient F r)
    (hQ : ∀ x : Q.subquotient.upper.Space,
      Langlands.Automorphic.IsCuspidal F (r + 1) (Q.subquotient.upper.toContinuous x) →
        Q.subquotient.projection x = 0) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (hm : ∑ i, (m i + 1) = r + 1)
      (T : ∀ i, CuspidalOperatorRealization F (m i))
      (P : ∀ i, CuspidalSpectralPresentation.{u, u} (T i))
      (h : ∀ i, CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents (P i)),
      1 < k ∧ IsFiniteInducedConstituent hm P h Q := by
  obtain ⟨k, m, hm, T, P, h, hc, x, hx, hker⟩ := cuspidalSupportExistence_selectedVector F r Q
  refine ⟨k, m, hm, T, P, h, ?_, hc⟩
  by_contra hk
  have hk₁ : k = 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · rw [Fin.sum_univ_zero] at hm
      omega
    · omega
  subst hk₁
  have hcuts : (⟨1, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩ : BlockShape (r + 1)).cuts =
      ∅ :=
    Finset.card_eq_zero.mp ((BlockShape.cuts_card _).trans rfl)
  apply hx
  apply hQ x
  apply isCuspidal_of_finiteSmoothBlockConstantTerm_eq_zero F (Q.subquotient.upper.ambient x)
  intro t ht
  have hs : (⟨1, fun i => m i + 1, fun _ => Nat.succ_pos _, hm⟩ : BlockShape (r + 1)).cuts ⊂ t := by
    rw [hcuts]
    exact Finset.empty_ssubset.mpr ht
  funext g
  exact (mem_realizedBlockConstantTermKernel F _ _ x).mp (hker t hs) g

end Langlands.Global
