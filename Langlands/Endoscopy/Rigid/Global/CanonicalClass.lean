import Langlands.Endoscopy.Rigid.Global.FiniteTransitionStatement
import Langlands.Endoscopy.Rigid.Global.FiniteLift
import Langlands.Endoscopy.Rigid.Global.LocalCanonical

/-! # The two conditions on the global rigid class

Kaletha, *Global rigid inner forms*, §3.5. The finite condition can be
checked on a single admissible tower assuming finite compatibility.
The adelic condition is imposed separately.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois NumberField ClassFieldTheory.Global

universe u

variable {F : Type u} [Field F] [NumberField F]
  {ι : PlaceEmbeddings F (AlgebraicClosure F)} {S : Tower F} {ξ η : BandH2 ι}

/-- The global class induces the arithmetic rigid class at every admissible index. -/
def BandH2.FiniteCondition (ξ : BandH2 ι) : Prop :=
  ∀ (i : Index F) (hi : i.Admissible ι), (ξ.finiteImage i).IsDistinguished hi

/-- The finite rigid classes and the single adelic class of the local extensions
are both prescribed. Admissibility of the tower is a separate hypothesis. -/
structure BandH2.IsCanonical (S : Tower F) (ξ : BandH2 ι) : Prop where
  finite : ξ.FiniteCondition
  adelic : ξ.AdelicCondition S

theorem BandH2.FiniteCondition.finiteImage_eq (hξ : ξ.FiniteCondition) (hη : η.FiniteCondition)
    (hS : S.Admissible ι) (i : Index F) : ξ.finiteImage i = η.finiteImage i := by
  obtain ⟨n, h⟩ := S.covers i
  have e := (hξ _ (hS n)).unique (hη _ (hS n))
  rw [← ξ.down_finiteImage h, ← η.down_finiteImage h, e]

theorem BandH2.finiteCondition_iff (ht : FiniteTransitionStatement.{u}) (hS : S.Admissible ι) :
    ξ.FiniteCondition ↔ ∀ n, (ξ.finiteImage (S.stage n)).IsDistinguished (hS n) := by
  refine ⟨fun h n => h _ (hS n), ?_⟩
  intro h i hi
  obtain ⟨n, hn⟩ := S.covers i
  rw [← ξ.down_finiteImage hn]
  exact ht F ι _ _ hn hi (hS n) _ (h n)

namespace Tower

variable (ht : FiniteTransitionStatement.{u}) (hS : S.Admissible ι)
  (hInf : ∀ n, (S.stage n).InfiniteCompatibility ι)

/-- The distinguished compatible family, using the archimedean component comparison
and compatibility of the finite classes. -/
def distinguishedSystem : S.FiniteClasses ι :=
  ⟨fun n => Index.distinguishedClass (hS n) (hInf n), fun n =>
    (ht F ι _ _ (S.mono (Nat.le_succ n)) (hS n) (hS (n + 1)) _
      (Index.distinguishedClass_spec _ (hInf (n + 1)))).unique
        (Index.distinguishedClass_spec _ (hInf n))⟩

theorem finiteImages_eq_iff :
    ξ.finiteImages S = distinguishedSystem ht hS hInf ↔ ξ.FiniteCondition := by
  rw [BandH2.finiteCondition_iff ht hS]
  constructor
  · intro h n
    have hn : ξ.finiteImage (S.stage n) = Index.distinguishedClass (hS n) (hInf n) :=
      congrArg (fun x : S.FiniteClasses ι => x.val n) h
    rw [hn]
    exact Index.distinguishedClass_spec _ _
  · intro h
    exact Subtype.ext (funext fun n => (h n).unique (Index.distinguishedClass_spec _ (hInf n)))

theorem finiteCondition_lift : (distinguishedSystem ht hS hInf).lift.FiniteCondition :=
  (finiteImages_eq_iff ht hS hInf).mp (Tower.FiniteClasses.finiteImages_lift _)

include ht hS in
theorem exists_finiteCondition_of_real (hr : RealFundamentalClassStatement.{u}) :
    ∃ ξ : BandH2 ι, ξ.FiniteCondition :=
  ⟨_, finiteCondition_lift ht hS (fun n => (S.stage n).infiniteCompatibility_of_real ι hr)⟩

include ht hS in
theorem exists_finiteCondition_of_complex (hc : ∀ v : InfinitePlace F, v.IsComplex) :
    ∃ ξ : BandH2 ι, ξ.FiniteCondition :=
  ⟨_, finiteCondition_lift ht hS (fun n => (S.stage n).infiniteCompatibility_of_complex ι hc)⟩

end Tower

end Langlands.Endoscopy.Rigid.Global
