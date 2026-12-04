import Langlands.Global.HeckeCharacterNormKernel
import Mathlib.RingTheory.Norm.Basic

/-! # A norm-kernel Hecke character with a prescribed component at a place

Let `E/F` be a cyclic Galois extension of number fields and `v` a finite place of `F` with a
single place of `E` above it. A character `κ` of `F_vˣ` whose kernel is the norm group of the
local extension `F_v ⊗_F E` is the component at `v` of a Hecke character of `F` whose kernel is
exactly the image of the idele-class norm from `E` (Henniart–Herb 1995, §8.2, printed p. 173).
This module states the existence and does not prove it. See the paired Markdown.
-/

noncomputable section

universe uF uE

set_option autoImplicit false

namespace Langlands.Global.HeckeCharacter

open scoped TensorProduct

/-- Let `E/F` be a cyclic Galois extension of number fields and `v` a finite place of `F` such
that exactly one finite place of `E` lies above `v`. For every character `κ` of `F_vˣ` whose
kernel is the image of `(F_v ⊗_F E)ˣ` under the norm of the `F_v`-algebra `F_v ⊗_F E`, there is
a Hecke character `η` of `F` whose kernel is exactly the image of the idele-class norm from `E`
(`HasNormKernel`) and whose component at `v` (`finiteComponent`) is `κ`. -/
def CyclicNormKernelCharacterAtPlaceStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] (v : FinitePlace F),
    (∀ w w' : AdelicFunctoriality.FinitePlacesAbove E v, w = w') →
    ∀ κ : (v.adicCompletion F)ˣ →* ℂˣ,
      κ.ker = (Units.map (Algebra.norm (v.adicCompletion F) :
        (v.adicCompletion F ⊗[F] E) →* v.adicCompletion F)).range →
      ∃ η : HeckeCharacter F, η.HasNormKernel E ∧ ∀ x, η.finiteComponent v x = κ x

end Langlands.Global.HeckeCharacter
