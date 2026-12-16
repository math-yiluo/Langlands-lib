# Frames on affine tests

`Langlands.GroupScheme.GLFrame.Projective R r` is the groupoid of finite projective
modules of constant rank `r` over a commutative ring `R`. Its objects carry a
`ModuleCat R` object and proofs of finiteness, projectivity and the equality
`Module.rankAtStalk M p = r` at every prime `p`. Arrows are precisely isomorphisms
in `ModuleCat R`. The ring and the module carriers live in the same universe.
No condition of reducedness, nontriviality or positive rank is imposed.

For `f : R ⟶ S`, `extend f r` applies `ModuleCat.extendScalars f.hom` to
objects and to isomorphisms. The module is definitionally `S ⊗[R] M` with the
algebra structure from `f`. Tensor product preserves the required finiteness and
projectivity here, and `Module.rankAtStalk_baseChange` computes the new rank at
a prime by contraction. The arrows `unit` and `comp` use Mathlib's comparison
isomorphisms for the identity and for successive extensions, respectively.
The latter goes from direct to iterated extension.

`Frame P f` consists of the `S`-linear isomorphisms from `S^r` to the extended
module. `act g` precomposes with the inverse of the column action of `g`, the
convention for a left action. `mapFrame` postcomposes with an extended module
isomorphism. `standard` is the free module of functions on `Fin r`. For this
module the stalk rank calculation uses nontriviality only in the presence of a
prime. Its `standardFrame` is the inverse of `TensorProduct.piScalarRight`,
the coordinate identification sending `s ⊗ v` to `(s f(vᵢ))ᵢ`.

For `g : S ⟶ T`, `rebase` applies the comparison between direct and iterated
extension to the target of a frame over `T`. The operation `restrict g` extends
an `S`-frame by applying its scalar extension to the standard `T`-frame and
then undoing `rebase`.

These are internal algebraic definitions obtained by taking the isomorphisms
from the standard free module in the core of the constant rank subcategory and
using the tensor product comparison maps. They provide the module side of a
frame torsor comparison. The inverse of a frame is a trivialization in the
direction from the extended module to the free one.
