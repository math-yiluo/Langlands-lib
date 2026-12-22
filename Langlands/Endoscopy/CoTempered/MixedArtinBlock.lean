import Langlands.Endoscopy.CoTempered.MixedBlockLift
import Langlands.Endoscopy.CoTempered.MixedArtinLabel
import Langlands.Endoscopy.GLNormalizationProof
import Langlands.WeilDeligne.IrreducibleBlockIndecomposable

/-! # Artin parameters of individual geometric blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence AssemblyWellDefined PadicField.TopologicalData
open WeilDeligneRepresentation
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Geometric Weil representation and symmetric power degree of a single block. -/
structure ArtinBlock (F : PadicField.{u} p) (E : Extension F) where
  weil : LocalWeilRepresentation.{u,t} (E.asPadicField (p := p))
  regular : weil.IsContinuous ∧ weil.IsIrreducible
  m : ℕ

namespace ArtinBlock
variable (X : ArtinBlock.{u,t} F E)
local notation "K" => E.asPadicField (p := p)

abbrev rank := X.weil.rank * (X.m + 1)

theorem pos : 0 < X.rank :=
  Nat.mul_pos (rank_pos_of_isIrreducible K X.regular.2) (Nat.succ_pos _)

abbrev pair := block (localNormCharacter K).toMonoidHom X.weil (X.m + 1)

/-- A geometric L-representation before contragredience. -/
def model : BlockLift.Model K X.pair X.rank (BlockLift.character K X.weil X.m.succPNat) :=
  (BlockLift.special K X.weil X.regular.1 X.regular.2 X.m.succPNat).some

/-- Transfer the dual of the geometric lift to the common closure. -/
def rep : LRep nonarchimedean (weilSubgroup F E) X.rank :=
  changeWeil (standaloneWeilEquiv F E).symm (dualL X.model.rep)

theorem standalone : changeWeil (standaloneWeilEquiv F E) X.rep = dualL X.model.rep := by
  apply Subtype.ext
  apply MonoidHom.ext
  rintro ⟨w,b⟩
  let s := standaloneWeilEquiv F E
  change (dualL X.model.rep).val (s.symm (s w),b) = _
  rw [s.symm_apply_apply]

/-- Passage back through the Artin correspondence recovers the given geometric pair. -/
theorem parameter : parameterForget K (artinWD.{u,t} K X.pos
    (changeWeil (standaloneWeilEquiv F E) X.rep)) = classOf X.pair := by
  rw [X.standalone]
  refine (GLNormalization.parameterForget_dual K _).trans ?_
  change dualClass (classOf (localWDPair.{u,t} K (dualL X.model.rep))) = _
  have h : classOf (localWDPair.{u,t} K (dualL X.model.rep)) =
      dualClass (classOf (localWDPair.{u,t} K X.model.rep)) :=
    (classOf_eq_iff _ _).mpr ⟨localWDPairDualEquiv K _⟩
  rw [h, GLNormalization.dualClass_dualClass]
  exact (classOf_eq_iff _ _).mpr ⟨X.model.pair⟩

/-- The Weil character of the contragredient before the centering shift. -/
def weilTrace (w : weilSubgroup F E) : ℂ :=
  LinearMap.trace ℂ X.weil (X.weil.representation ((standaloneWeilEquiv F E).symm w)⁻¹)

private theorem geometric_half (w : weilSubgroup F E) :
    (localGeometricNorm K).half ((standaloneWeilEquiv F E).symm w)⁻¹ =
      (artinNorm F E).half w := by
  apply congrArg Real.sqrt
  apply Complex.ofReal_injective
  rw [← localGeometricNorm_spec]
  change (localNormCharacter K (((standaloneWeilEquiv F E).symm w)⁻¹) : ℂ) = _
  rw [← map_inv, standaloneWeilEquiv_symm_normCharacter]
  erw [geometricNorm_spec]
  change ((artinNorm F E).norm (w⁻¹)⁻¹ : ℂ) = _
  rw [inv_inv]

theorem trace (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace (X.rep.val (w,b)).val = X.weilTrace w *
      (((artinNorm F E).half w : ℂ) ^ X.m * BlockLift.symmetricTrace X.m.succPNat b⁻¹) := by
  let s := standaloneWeilEquiv F E
  change Matrix.trace ((X.model.rep.val (s.symm w,b))⁻¹).val.transpose = _
  rw [← map_inv, Matrix.trace_transpose, X.model.character]
  change X.weilTrace w * (((localGeometricNorm K).half (s.symm w)⁻¹ : ℂ) ^ X.m * _) = _
  rw [geometric_half]
  rfl

variable (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- The segment starting at the supercuspidal image of the uncentered Weil class. -/
def seg : Segment.{max u l,u} (E.asPadicField (p := p)).canonicalTopologicalData :=
  segmentOf.{u,t,max u l} (E.asPadicField (p := p)) c₀ (d := X.weil.rank - 1)
    (irreducibleClassOf.{u,t} K X.weil X.regular) X.m

theorem label : artinLabel.{u,t,l} (F := F) (E := E) c₀ X.rep = {X.seg c₀} := by
  apply (artinLabel_spec c₀ _ X.pos).unique
  refine ⟨1,fun _ => X.weil.rank - 1,fun _ => X.m,
    fun _ => irreducibleClassOf K X.weil X.regular,?_,?_⟩
  · exact ⟨fun _ => X.weil,X.pair,fun _ => rfl,X.parameter.symm,
      ⟨directSumFinOneEquiv (fun _ => X.pair)⟩⟩
  · simp [multisegmentOf,List.ofFn_succ,seg]
    rfl

end ArtinBlock
end Langlands.Endoscopy.CoTempered.MixedOperators
