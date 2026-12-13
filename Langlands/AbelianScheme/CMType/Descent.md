# Descent of integral multiplication along an algebraic extension

`Langlands.AbelianScheme.CM.descendAction` starts with an algebraic
extension $k/F$, an abelian variety over $k$ and a ring acting on it that
is finitely generated as an abelian group. It gives a finite extension
$K/F$ inside $k$, an abelian variety with an action over $K$, and an
isomorphism after scalar extension to $k$ intertwining the two actions.
This applies to a ring of integers acting over the algebraic closure of a
p-adic field.

The proof adapts the arguments of `FiniteFieldModel` and
`FiniteFieldHomDescent` to arbitrary ground fields and a family of
endomorphisms. `CM.comparison` is `baseChangeCompIso` transported along
the given equality of maps of bases. Its naturality identifies the direct
and iterated pullbacks of an endomorphism. Its scheme projections satisfy
the two equations for the comparison of models in finite presentation
descent.

First use `subalgebraDescent` and adjoin to $F$ the finitely many ring
generators of the resulting subalgebra. The extension is finite by
algebraicity. Given a model and one further endomorphism over $k$, apply
finite presentation descent to its underlying scheme map. The resulting
finitely generated subalgebra over the model field is itself a finite
extension since it is algebraic. The projection equations identify the
pullback of the descended map with the conjugated endomorphism. Faithful
pullback reflects the group law by `isMonHom_of_faithfulMap`.

Induction on a finite set of endomorphisms enlarges the model field one
extension at a time. Naturality of the comparison preserves the previous
identifications at each step. Apply this to the images of a finite system
of additive generators. The elements whose actions lie in the range of
base change form a $\mathbb Z$-submodule containing those generators, so
all actions descend. Finally base change is injective on endomorphisms,
and `CM.liftAction` gives all the ring relations at once.
