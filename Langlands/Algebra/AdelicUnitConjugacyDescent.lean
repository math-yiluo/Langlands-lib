import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Global.Adelic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Descent of conjugacy in finite free adelic algebras -/

set_option autoImplicit false

open NumberField
open Langlands.CentralSimple Langlands.Global

namespace Langlands

/-- Conjugacy in a finite free algebra over a number field's adeles
descends along a faithfully flat extension of the adele ring. -/
def AdelicUnitConjugacyDescent : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (A : Type) [Ring A] [Algebra (Adeles k) A] [Module.Free (Adeles k) A]
    [Module.Finite (Adeles k) A]
    (S : Type) [CommRing S] [Algebra (Adeles k) S] [Module.FaithfullyFlat (Adeles k) S]
    (a b : Aˣ),
    IsConj (extendUnit (F := Adeles k) S a) (extendUnit (F := Adeles k) S b) → IsConj a b

end Langlands
