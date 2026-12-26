# Pinning parameters for ordinary and folded reflections

The point calculation in the reduction of Mœglin–Waldspurger I.6.3(13)
uses a parameter $t$ such that $r(v)\theta(t)=t$ and the second transported
word is the first multiplied on the left by the coroot product at $t$.
These two conditions form `ReflectionBlock.WordParameter`.

`FoldedLift.rescale` acts on special linear matrices by conjugation by an
invertible diagonal matrix. Determinants cancel. In rank one the diagonal
$(a,1)$ changes the pinned reflection to its product on the left with
the coroot at $a$. In rank two the diagonal $(ab,b,1)$ scales the two
simple upper entries by $a,b$. The longest lift acquires the highest
coroot at $ab$, as seen from the entries, and the diagonal commutes with
the highest coroot. In characteristic zero the pinned symmetric square
already contributes the highest coroot at $1/2$. Consequently the
rescaled folded reflection uses $ab/2$.

`ReflectionBlock.Weights` specifies an injective family of pinning vectors
with the indicated twisted action. The projection of its weights is the
root evaluation of the block and the projection intertwines the twists.
Fixedness of the vector tuple therefore gives the parameter equation after
projection. `ordinary` and `folded` assume that the transported words are
images of the two indicated matrix families under a common homomorphism
respecting the coroot coordinates. Applying the matrix identities inside
this homomorphism proves `WordParameter` for the entire family. The
folded case uses the product projection and requires that the twist fix
the constant tuple of twos. This last condition preserves the parameter
equation after division by two.
