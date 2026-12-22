import Langlands.Endoscopy.CoTempered.MixedArtinBlock
import Langlands.Endoscopy.Parameter.LocalWDInjection

/-! # Block coordinates for Artin parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence WeilDeligneRepresentation _root_.Matrix
universe u t
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {n : ℕ}

/-- A single change of basis realizing the Artin parameters of special blocks
simultaneously for all Weil and Deligne elements. -/
structure BlockDecomposition (φ : LRep nonarchimedean (weilSubgroup F E) n) where
  k : ℕ
  X : Fin k → ArtinBlock.{u,t} F E
  e : (Σ i, Fin (X i).rank) ≃ Fin n
  g : Matrix.GeneralLinearGroup (Fin n) ℂ
  diag : ∀ z, g.val * (φ.val z).val * (g⁻¹).val =
    reindex e e (blockDiagonal' fun i => ((X i).rep.val z).val)

namespace BlockDecomposition
local notation "K" => E.asPadicField (p := p)

private theorem blocks {a : ℕ+} (D : WeilDeligneClass.{u,t} (E.asPadicField (p := p)) a)
    : ∃ (k : ℕ) (X : Fin k → ArtinBlock.{u,t} F E),
      classOf (directSum fun i => (X i).pair) = parameterForget K D := by
  obtain ⟨⟨A, hA⟩, hAD⟩ := Quotient.exists_rep D.val
  have : CompactSpace (localDegree K).toMonoidHom.ker :=
    isCompact_iff_compactSpace.mp (localInertia_isCompact K)
  obtain ⟨k, b, hb, ⟨e⟩⟩ := ParameterNormalForm.exists_blocks
    (localNormCharacter K).toMonoidHom (localDegree K).toMonoidHom
    Blocks.decompositionExistence.{u,t} (localDegree_surjective K) A hA
  let X : Fin k → ArtinBlock.{u,t} F E := fun i =>
    ⟨(b i).representation, ⟨((localWeilContinuity K (b i).representation).2.2.1).mpr (hb i).2,
      (hb i).1⟩, (b i).length - 1⟩
  have he : ∀ i, Nonempty (WeilDeligneRepresentation.Equiv (X i).pair
      ((b i).pair (localNormCharacter K).toMonoidHom)) := by
    intro i
    change Nonempty (WeilDeligneRepresentation.Equiv (block _ (b i).representation
      ((b i).length - 1 + 1)) _)
    rw [Nat.sub_add_cancel (b i).length_pos]
    exact ⟨WeilDeligneRepresentation.Equiv.refl _⟩
  refine ⟨k, X, Eq.trans ((classOf_eq_iff _ A).mpr
    ⟨(directSumEquiv fun i => (he i).some).trans e.symm⟩) ?_⟩
  change _ = frobeniusSemisimpleClassForget _ _ D.val
  rw [← hAD]
  rfl

private theorem sum_parameter {k : ℕ} (X : Fin k → ArtinBlock.{u,t} F E)
    (e : (Σ i, Fin (X i).rank) ≃ Fin n) (hn : 0 < n)
    (ρ : LRep nonarchimedean (localWeilGroup K) n)
    (hρ : ∀ z, (ρ.val z).val = reindex e e (blockDiagonal' fun i =>
      ((changeWeil (standaloneWeilEquiv F E) (X i).rep).val z).val)) :
    parameterForget K (artinWD.{u,t} K hn ρ) = classOf (directSum fun i => (X i).pair) := by
  let Y := fun i => changeWeil (standaloneWeilEquiv F E) (X i).rep
  have h : ∀ i, classOf (dual (localWDPair.{u,t} K (Y i))) = classOf (X i).pair := fun i =>
    (GLNormalization.parameterForget_dual K
      (localWDClass.{u,t} K ⟨_,(X i).pos⟩ (lClassOf (Y i)))).symm.trans (X i).parameter
  rw [← directSumClass_classOf, ← funext h, directSumClass_classOf]
  refine (GLNormalization.parameterForget_dual K _).trans ?_
  change classOf (dual (localWDPair.{u,t} K ρ)) = _
  exact (classOf_eq_iff _ _).mpr ⟨(WeilDeligneRepresentation.dualEquiv
    (TraceSum.diagonalEquiv e ρ Y hρ)).symm.trans (AssemblyDual.dualDirectSumEquiv _)⟩

theorem exists_decomposition (φ : LRep nonarchimedean (weilSubgroup F E) n) (hn : 0 < n) :
    Nonempty (BlockDecomposition.{u,t} φ) := by
  let s := standaloneWeilEquiv F E
  let ψ := changeWeil s φ
  let D := artinWD.{u,t} K hn ψ
  obtain ⟨k,X,hX⟩ := blocks D
  have hr : ∑ i, (X i).rank = n := by
    have hd : classRank (parameterForget K D) = n := D.property
    rw [← hX] at hd
    change (directSum fun i => (X i).pair).rank = n at hd
    simpa only [WeilDeligneRepresentation.rank_directSum,ArtinBlock.pair,rank_block] using hd
  let e : (Σ i, Fin (X i).rank) ≃ Fin n := Fintype.equivOfCardEq (by simp [hr])
  let Y := fun i => changeWeil s (X i).rep
  obtain ⟨ρ,hρ⟩ := directSumL Y e
  have he : lClassOf ψ = lClassOf ρ := by
    apply localWDClass_injective.{u,t} K ⟨n,hn⟩
    apply (GLNormalization.parameterDual_involutive K).injective
    apply parameterForget_injective
    exact hX.symm.trans (sum_parameter X e hn ρ hρ).symm
  obtain ⟨g,hg⟩ := Quotient.exact he
  refine ⟨⟨k,X,e,g,?_⟩⟩
  rintro ⟨w,b⟩
  obtain ⟨w,rfl⟩ := s.surjective w
  change g.val * (ψ.val (w,b)).val * (g⁻¹).val = _
  rw [← Units.val_mul, hg, ← Units.val_mul, mul_inv_cancel_right, hρ]
  rfl

variable {φ : LRep nonarchimedean (weilSubgroup F E) n} (B : BlockDecomposition.{u,t} φ)

theorem trace (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace (φ.val (w,b)).val = ∑ i, Matrix.trace ((B.X i).rep.val (w,b)).val := by
  rw [← Matrix.trace_units_conj B.g, B.diag, ← trace_blockDiagonal']
  exact Equiv.sum_comp B.e.symm (fun z => (blockDiagonal' fun i =>
    ((B.X i).rep.val (w,b)).val) z z)

end BlockDecomposition
end Langlands.Endoscopy.CoTempered.MixedOperators
