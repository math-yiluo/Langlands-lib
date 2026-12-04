# Finite-order wild action at a henselian end

Laumon (1987), Lemme (2.1.2.2), p. 152, gives finiteness of the wild
image for a continuous \(\ell\)-adic \(P\)-module defined over a finite
extension of \(\mathbf Q_\ell\): the action of the wild inertia \(P\)
factors through a finite quotient. In the henselian end model,
every element of `endWildInertia k` is the image under `completionRestriction k` of an element of the wild inertia of `LaurentSeries k`, by `mem_map_localWildInertia_of_mem_endWildInertia`.

For a continuous representation `A` of the end Galois group with a finite
model, restriction along `completionRestriction k` keeps both properties
(`isLadicContinuous_restrict`, `isLadicDefinedOverFiniteExtension_restrict`).
For the restricted representation `wildImageFinite` gives a finite Galois
level through which the wild action factors. A positive power of a wild
element is trivial at this finite level, so the same power of its operator
is the identity. Applied to a lift of a wild element of the end, this
proves `isOfFinOrder_representation_of_mem_endWildInertia`.

`isOfFinOrder_of_isContinuousFiniteModelStalk` carries the same power
identity to a stalk with a continuous finite model
(`IsContinuousFiniteModelStalk`). The additive equivalence of the model
intertwines the action, so it also intertwines the iterates of each
operator. This supplies the finite-order hypothesis in the extension
argument for the tame local Fourier transforms in (2.5.3).
