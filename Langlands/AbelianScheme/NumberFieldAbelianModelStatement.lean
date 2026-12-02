import Langlands.AbelianScheme.Basic
import Langlands.Global.AdelicGenericFiberPoints

/-! # Smooth proper number-field models carrying an abelian scheme

Spreading out over a ring of `S`-integers: a smooth proper scheme over a number field `K`
together with an abelian scheme over it has a smooth proper model over the `S`-integers of
`K`, for some finite set `S` of finite places, carrying an abelian scheme whose base change to
the generic fibre is the given one. See `NumberFieldAbelianModelStatement.md`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Global

namespace Langlands.AbelianScheme

/-- **Abelian schemes over smooth proper number-field schemes spread out** (EGA IV₃ 8.8.2,
8.10.5 and 9.7.7; EGA IV₄ 17.7.8). Let `K` be a number field, `X` a smooth proper scheme
over `Spec K` and `A` an abelian scheme over `X`. There are a finite set `S` of finite places
of `K`, a smooth proper scheme `M` over the ring of `S`-integers `𝓞_{K,S}`, an isomorphism
`e` from the generic fibre `M ×_{𝓞_{K,S}} K` of `M` to `X` over `Spec K`, and an abelian
scheme `B` over `M`, such that the base change of `B` along the composite
`X ≅ M ×_{𝓞_{K,S}} K ⟶ M` is isomorphic to `A` as an abelian scheme over `X`. -/
def NumberFieldAbelianModelStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K]
    (X : Over (Spec (CommRingCat.of K))) [Smooth X.hom] [IsProper X.hom]
    (A : AbelianScheme X.left),
    ∃ (S : Finset (FinitePlace K))
      (M : Over (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K))))
      (e : numberFieldModelGenericFiber K S M ≅ X) (B : AbelianScheme M.left),
      Smooth M.hom ∧ IsProper M.hom ∧
        Nonempty ((baseChange (e.inv.left ≫ pullback.fst M.hom
          (Spec.map (CommRingCat.ofHom
            ((S : Set (FinitePlace K)).integer K).toSubring.subtype)))).obj B ≅ A)

end Langlands.AbelianScheme
