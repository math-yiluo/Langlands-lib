# Fibres of morphisms that lower the generic transcendence degree

The module `Langlands.AlgebraicGeometry.FiberGeneralization` states and proves
`ResidueFieldTrdegFiberGeneralizationStatement`. A morphism of schemes over a field that
strictly lowers the transcendence degree of the generic residue field has
positive-dimensional fibres through closed points. Each such point has a proper
generization in its fibre.

## `ResidueFieldTrdegFiberGeneralizationStatement`

The statement quantifies over a field `K : Type u`, schemes `U` and `Z`, structure
morphisms `p : U ⟶ Spec K` and `q : Z ⟶ Spec K`, and a morphism `a : U ⟶ Z`. Assume:

- `U` is irreducible;
- `a ≫ q = p`, and `p` is locally of finite type;
- `x : U` is a closed point;
- `Scheme.residueFieldTrdeg q (a η) < Scheme.residueFieldTrdeg p η`, where `η` is the
  generic point of `U`.

Then there is `y : U` with `y ≠ x`, `y ⤳ x` and `a y = a x`.

`Scheme.residueFieldTrdeg b y` is the definition of the pinned `weil-conjectures`
package (module `WeilConjectures.AlgebraicGeometry.Sites.SupportDimension`): the
transcendence degree of the residue field `κ(y)` over `K`, for the `K`-algebra
structure induced by `b`. The statement needs neither finite type nor integrality of
`Z`. Integrality of `U` enters only through irreducibility.

Closedness of `x` cannot be dropped. Take the projection of the affine plane onto the
affine line and let `x` be the generic point of the fibre over `0`. The trdeg drops
from 2 to 1, but no point of that fibre is a proper generization of `x`.

## Source and provenance

This is the dimension estimate in Rosenlicht's argument as presented by J. S. Milne,
*Algebraic Groups* (2022 corrected reprint, source ID `milne-2022-algebraic-groups`),
proof sketch of Proposition 8.25, printed p.154 / PDF p.165. There `G` acts on a
complete variety `X̄` with boundary `E`, and the isotropy group `H` of a boundary point
`P` satisfies `dim G − dim H = dim(G/H) ≤ dim E ≤ dim G − 1`, so `dim H ≥ 1`. The
present statement is the fibre-dimension part of that count, phrased for a single
morphism. The orbit map lands in the boundary divisor, which lowers the generic
transcendence degree. Its fibre through the unit then contains a proper generization of
the unit, and so has positive dimension.

The statement is derived. The proof uses the openness of the quasi-finite locus, a
consequence of Zariski's main theorem, in Mathlib's form
`AlgebraicGeometry.Scheme.Hom.isOpen_quasiFiniteAt`.

## Proof

All results are in the namespace `Langlands.AlgebraicGeometry.FiberGeneralization`.

1. `isOpen_singleton_of_isClosed_of_forall_specializes`: in a Noetherian quasi-sober
   space, a closed point `x` without proper generizations is open. Its irreducible
   component has a generic point specializing to `x`, which therefore is `x`. So the
   component is `{x}`. Mathlib's
   `NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent` gives a
   nonempty open set inside it.
2. `quasiFiniteAt_of_forall_specializes`: if `f` is locally of finite type, `x` is
   closed, and no proper generization of `x` has the same image, then `f` is
   quasi-finite at `x`. The fibre `f.fiber (f x)` is locally of finite type over
   `κ(f x)`, hence locally Noetherian. Inside an affine open of the fibre containing
   `f.asFiber x`, that point is closed and has no proper generization, so step 1 makes
   it open. Mathlib's `quasiFiniteAt_iff_isOpen_singleton_asFiber` concludes.
3. `finite_residueFieldMap_of_quasiFiniteAt`: where `f` is quasi-finite, the singleton
   of `f.asFiber x` is open in the fibre. So `f.asFiberHom x` is an immersion, and
   `Spec κ(x) → Spec κ(f x)` is locally of finite type. The residue field extension is
   then of finite type, hence finite, by `RingHom.finite_iff_finiteType_of_isJacobsonRing`.
4. `residueFieldTrdeg_comp_eq_of_finite`: if `κ(f x)` → `κ(x)` is finite, then
   `residueFieldTrdeg (f ≫ q) x = residueFieldTrdeg q (f x)`. The proof combines the
   package lemmas `Scheme.residueFieldHomOfOver_eq_residueFieldAlgebraMap` and
   `Scheme.Hom.residueFieldAlgebraMap_comp`, the tower formula `trdeg_add_eq`, and
   `trdeg_eq_zero` for the algebraic extension.
5. `exists_specializes_fiber_of_residueFieldTrdeg_lt`: suppose the conclusion fails.
   Then `a` is locally of finite type (as `a ≫ q = p` is), and step 2 makes `a`
   quasi-finite at `x`. The quasi-finite locus is open and nonempty, so it contains `η`.
   Steps 3 and 4 then give equality of the two transcendence degrees, contradicting the
   strict inequality.

`residueFieldTrdegFiberGeneralization` proves the proposition from step 5.
