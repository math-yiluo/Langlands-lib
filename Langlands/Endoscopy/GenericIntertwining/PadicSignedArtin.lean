import Langlands.Endoscopy.GenericIntertwining.QuadraticRootBasis
import Langlands.Endoscopy.GenericIntertwining.PadicArtinWeights
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonals

/-! # Transport of labelled diagonals to Artin factors at minus one -/

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.LocalFactor LocalFactor.CommonClosure Correspondence Parameter
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open ArtinBlocks

universe u v

/-- At a lift of minus one, transport a labelled diagonal at the inverse lift
through the Artin convention and an equivalence of Weil–Deligne pairs.
The entries may include signs attached to individual labels. -/
def PadicSignedArtinStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (E : Extension F) (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
    ∀ {n : ℕ} (φ : LRep .nonarchimedean (weilSubgroup F E) n) (P : Pair.{u,v} F E),
    Nonempty (WeilDeligneRepresentation.Equiv P (artinFactorPair.{u,v} F E φ)) →
    ∀ {T : Type} (s : Finset T) (d : ↥s → ℂ),
      IndexedDiagonal (φ.val (w⁻¹, 1)) d → DiagonalOn (P.representation w) s d

end Langlands.Endoscopy.GenericIntertwining
