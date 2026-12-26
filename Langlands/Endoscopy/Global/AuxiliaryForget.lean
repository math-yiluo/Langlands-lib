import Langlands.Endoscopy.Global.QuasiSplitAuxiliary

/-! # Quasi-split auxiliary data as auxiliary data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme
open Langlands.Stabilization.Geometric

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

namespace Realization

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {D : S.Datum} {R : Realization D}

namespace QuasiSplitAuxiliary

variable (A : R.QuasiSplitAuxiliary)

/-- Quasi-split auxiliary data, with the condition that `G̃'` is quasi-split forgotten. -/
def toAuxiliary : R.Auxiliary where
  base := A.base
  baseIndex := A.baseIndex
  baseIso := A.baseIso
  H := A.H
  extension := A.extension
  index := A.index
  index_base := A.index_base
  simplyConnected := A.simplyConnected
  galoisL := A.galoisL
  dualModel := A.dualModel
  baseClosure := A.baseClosure
  closure := A.closure
  localDualModel := A.localDualModel
  embedding := A.embedding
  continuous := A.continuous
  lies_over := A.lies_over
  mem := A.mem
  injective := A.injective
  dual := A.dual
  kernelCharacter := A.kernelCharacter

theorem toAuxiliary_H : A.toAuxiliary.H = A.H := rfl

theorem toAuxiliary_extension : A.toAuxiliary.extension = A.extension := rfl

theorem toAuxiliary_kernelCharacter : A.toAuxiliary.kernelCharacter = A.kernelCharacter := rfl

theorem toAuxiliary_embedding : A.toAuxiliary.embedding = A.embedding := rfl

/-- The designated component remains quasi-split after forgetting. -/
theorem toAuxiliary_quasiSplit : IsQuasiSplit (A.toAuxiliary.H.component A.toAuxiliary.index).G :=
  A.quasiSplit

theorem toAuxiliary_projection : A.toAuxiliary.projection = A.projection := rfl

theorem toAuxiliary_index : A.toAuxiliary.index = A.index := rfl

theorem toAuxiliary_group : A.toAuxiliary.group = A.group := rfl

theorem toAuxiliary_localIndex (v : Place F) : A.toAuxiliary.localIndex v = A.localIndex v :=
  rfl

theorem toAuxiliary_localTarget (v : Place F) : A.toAuxiliary.localTarget v = A.localTarget v :=
  rfl

theorem toAuxiliary_localProjection (v : Place F) :
    A.toAuxiliary.localProjection v = A.localProjection v :=
  rfl

theorem toAuxiliary_localProjectionPoints (v : Place F) :
    A.toAuxiliary.localProjectionPoints v = A.localProjectionPoints v :=
  rfl

theorem toAuxiliary_isImage (v : Place F) (y' : (A.localTarget v).points)
    (j : (S.G.localGroup v).Index) (y : (S.localComponent v j).points) :
    A.toAuxiliary.IsImage v y' j y ↔ A.IsImage v y' j y :=
  Iff.rfl

theorem toAuxiliary_isUnramifiedAt (v : FinitePlace F) :
    A.toAuxiliary.IsUnramifiedAt v ↔ A.IsUnramifiedAt v :=
  Iff.rfl

theorem toAuxiliary_isUnramifiedOutside (V : Finset (Place F)) :
    A.toAuxiliary.IsUnramifiedOutside V ↔ A.IsUnramifiedOutside V :=
  Iff.rfl

variable {A} {Z : GlobalCentralTorus S.G}

/-- The inverse image of a central induced torus, for the forgotten data. -/
def Central.toAuxiliary (C : A.Central Z) : A.toAuxiliary.Central Z where
  embed := C.embed
  central := C.central
  closed := C.closed
  torus := C.torus
  project := C.project
  inject := C.inject
  inject_embed := C.inject_embed
  preimage := C.preimage
  familyPreimage := C.familyPreimage
  extendedCharacter := C.extendedCharacter
  restricts := C.restricts

theorem Central.toAuxiliary_isTargetCharacter (C : A.Central Z) (ζ : Z.Character)
    (ζ' : C.torus.Character) :
    C.toAuxiliary.IsTargetCharacter ζ ζ' ↔ C.IsTargetCharacter ζ ζ' :=
  Iff.rfl

end QuasiSplitAuxiliary

namespace Auxiliary

variable (A : R.Auxiliary)

/-- Auxiliary data whose group `G̃'` is quasi-split, as quasi-split auxiliary data. -/
def toQuasiSplit (h : IsQuasiSplit (A.H.component A.index).G) : R.QuasiSplitAuxiliary where
  base := A.base
  baseIndex := A.baseIndex
  baseIso := A.baseIso
  H := A.H
  extension := A.extension
  index := A.index
  index_base := A.index_base
  simplyConnected := A.simplyConnected
  quasiSplit := h
  galoisL := A.galoisL
  dualModel := A.dualModel
  baseClosure := A.baseClosure
  closure := A.closure
  localDualModel := A.localDualModel
  embedding := A.embedding
  continuous := A.continuous
  lies_over := A.lies_over
  mem := A.mem
  injective := A.injective
  dual := A.dual
  kernelCharacter := A.kernelCharacter

theorem toQuasiSplit_toAuxiliary (h : IsQuasiSplit (A.H.component A.index).G) :
    (A.toQuasiSplit h).toAuxiliary = A :=
  rfl

end Auxiliary

theorem QuasiSplitAuxiliary.toAuxiliary_toQuasiSplit (A : R.QuasiSplitAuxiliary) :
    A.toAuxiliary.toQuasiSplit A.toAuxiliary_quasiSplit = A :=
  rfl

theorem QuasiSplitAuxiliary.toAuxiliary_injective :
    Function.Injective (QuasiSplitAuxiliary.toAuxiliary (R := R)) := by
  intro A B h
  rw [← A.toAuxiliary_toQuasiSplit, ← B.toAuxiliary_toQuasiSplit]
  congr

/-- Quasi-split auxiliary data are the auxiliary data whose group `G̃'` is quasi-split. -/
def quasiSplitAuxiliaryEquiv :
    R.QuasiSplitAuxiliary ≃ {A : R.Auxiliary // IsQuasiSplit (A.H.component A.index).G} where
  toFun A := ⟨A.toAuxiliary, A.toAuxiliary_quasiSplit⟩
  invFun A := A.1.toQuasiSplit A.2
  left_inv A := A.toAuxiliary_toQuasiSplit
  right_inv _ := rfl

end Realization

end Langlands.Endoscopy.Global
