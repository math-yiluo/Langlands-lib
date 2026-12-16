import Langlands.Endoscopy.ECR.BlockSign
import Langlands.Endoscopy.Parameter.SelfDualTwist
import Langlands.Endoscopy.Parameter.WeilArthurBlock

/-! # Weil realization of the signs attached to endoscopic factors -/

noncomputable section
namespace Langlands.Endoscopy.ECR
open Langlands.Endoscopy.Parameter LocalKind DualPairs
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical
universe u v w i l
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {C : Catalog.{u,v,w}} {s : QuadraticWeilLift F E}

/-- A homomorphism to the character domain, equivariant for the chosen lift, on
which the characters used in the catalog pull back continuously. -/
structure WeilPullback (C : Catalog.{u,v,w}) (s : QuadraticWeilLift F E) where
  toUnits : weilSubgroup F E →* C.U
  action : ∀ w, toUnits (s.action w) = C.conjugate (toUnits w)
  continuous : ∀ η, C.character η → Continuous (η.comp toUnits)

namespace WeilPullback
variable (R : WeilPullback C s) (η : C.U →* ℂˣ) (hη : C.character η)

/-- The pulled back Weil character. -/
def character : weilSubgroup F E →ₜ* ℂˣ := ⟨η.comp R.toUnits, R.continuous η hη⟩

theorem selfDual (h : ∀ z, η (C.conjugate z) = (η z)⁻¹) (w : weilSubgroup F E) :
    R.character η hη (s.action w⁻¹) = R.character η hη w := by
  change η (R.toUnits (s.action w⁻¹)) = η (R.toUnits w)
  rw [R.action, h, map_inv, map_inv, inv_inv]

end WeilPullback

/-- An Arthur class together with its matrix dimension. -/
abbrev SizedArthur (F : PadicField.{l} p) (E : Extension F) :=
  Σ n : ℕ, AClass nonarchimedean (weilSubgroup F E) n

/-- Realize the catalog blocks by GL Arthur classes, compatibly with twisting by
conjugate self-dual characters. Only equality up to conjugacy is required. -/
structure WeilCatalog (C : Catalog.{u,v,w}) (s : QuadraticWeilLift F E) where
  pull : WeilPullback C s
  realize : ∀ b, AClass nonarchimedean (weilSubgroup F E) (C.dim b)
  twist : ∀ (η : C.U →* ℂˣ) (hη : C.character η) (h : ∀ z, η (C.conjugate z) = (η z)⁻¹) b,
    (⟨_,realize (C.twist η b)⟩ : SizedArthur F E) =
      ⟨_,selfDualTwist (pull.character η hη) s.action s.norm_action (pull.selfDual η hη h) (realize b)⟩

namespace WeilCatalog
variable (R : WeilCatalog C s)

/-- The infinitesimal multiset of a single block. -/
def classes (b : C.Block) := infinitesimalClasses (R.realize b)

/-- The pair sign computed with all occurrences, including the non-good part. -/
def sign (L : Multiset C.Block) : ℂ := (-1 : ℂ) ^ pairCount s.conjugateDual (L.bind R.classes)

theorem classes_twist (η : C.U →* ℂˣ) (hη : C.character η)
    (h : ∀ z, η (C.conjugate z) = (η z)⁻¹) (b : C.Block) :
    R.classes (C.twist η b) = (R.classes b).map (twistBasisEquiv (R.pull.character η hη)) := by
  refine (congrArg (fun Y : SizedArthur F E => infinitesimalClasses Y.2) (R.twist η hη h b)).trans ?_
  exact infinitesimalClasses_twistAClass (R.pull.character η hη)
    (finite_selfDual_character _ s.action s.norm_action (R.pull.selfDual η hη h)).isCompact.closure _

theorem sign_factor {P : Parameter.{u,v,w,i} C} {L : Multiset C.Block} (T : P.Factor L) :
    R.sign T.param.blocks = R.sign L := by
  let χ := R.pull.character T.eta T.isCharacter
  have he : T.param.blocks.bind R.classes = (L.bind R.classes).map (twistBasisEquiv χ) := by
    rw [T.twisted, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun b _ => R.classes_twist T.eta T.isCharacter T.selfDual b
  rw [sign, sign, he, s.pairCount_twist χ (R.pull.selfDual T.eta T.isCharacter T.selfDual)]

end WeilCatalog
end Langlands.Endoscopy.ECR
