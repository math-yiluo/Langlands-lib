import Langlands.Global.Adelic
import Langlands.Global.AdelicFunctoriality.Inclusion

/-! # The norm square for a pushout of number fields -/

set_option autoImplicit false

open NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality

namespace Langlands.ClassFieldTheory.Global

universe u

/-- In a pushout square of number fields, the idèle norm commutes with the
inclusions induced by scalar extension. -/
def IdeleNormBaseChange
    (k K M P : Type u) [Field k] [NumberField k] [Field K] [NumberField K]
    [Field M] [NumberField M] [Field P] [NumberField P]
    [Algebra k K] [Algebra k M] [Algebra k P] [Algebra K P] [Algebra M P]
    [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsPushout k M K P] : Prop :=
  ∀ a : Ideles M,
    ideleNorm (K := K) (L := P) (ideleInclusion (K := M) a) =
      ideleInclusion (K := k) (ideleNorm (K := k) (L := M) a)

end Langlands.ClassFieldTheory.Global
