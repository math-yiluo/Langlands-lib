# Base change and transport of quotient sections

The defect uses the quotient sheaf
\[
 Q_\xi=\operatorname{coker}(\mathcal O_X\to\xi_*\mathcal O_Z)
\]
from `Langlands.AlgebraicGeometry.EquivariantNormalizationDefect`.
For a finite \(\xi:Z\to X\) and a base change \(p:X'\to X\), write
\(\xi':Z'\to X'\) and \(q:Z'\to Z\) for the pullback maps.
The key point for the group action is to identify the map on sections
with the specific transport used to define `normalizationDefectMap`.

## The quotient sheaf

`quotient_iso` starts with the structure sheaf base change isomorphism
\(p^*\xi_*\mathcal O_Z\simeq\xi'_*\mathcal O_{Z'}\) from
`Picard.StructureKernelFlatBaseChange`. Its adjoint is
`pushforwardStructureTransport`, by the adjunction formula for base
change and the identification of the pulled-back structure sheaf.
Compatibility with the structure maps and preservation of cokernels by
pullback give an isomorphism \(p^*Q_\xi\simeq Q_{\xi'}\). To identify its
adjoint, precompose with the cokernel projection. Naturality of adjunction
then reduces the equality to the preceding formula for the structure
sheaves and the defining factorization of `normalizationQuotientTransport`.

## The scalar extension isomorphism

Suppose \(X\to\operatorname{Spec}K\) is quasi-compact and quasi-separated,
and \(p\) is induced by a field extension \(K\to K'\). The flat base change
lemma `exists_linearEquiv_sections_pushforward_pullback` applies to the
quasi-coherent quotient. Composing with the isomorphism above gives the
comparison over the global function rings of the two affine bases.
`sections_aux` evaluates it on unit tensors using the adjunction formula.

`sections` changes the two function rings to the fields themselves via
`Scheme.ΓSpecIso`. Naturality provides the compatibility of the scalar
maps. The auxiliary `change_rings` uses the resulting scalar towers to
replace the tensor factors and balancing ring, preserving unit tensors.
The resulting \(K'\)-linear isomorphism
\[
 E: K'\otimes_K H^0(X,Q_\xi)\simeq H^0(X',Q_{\xi'})
\]
sends \(1\otimes m\) to the image of \(m\) by quotient transport.

## Intertwining endomorphisms

For two composable squares, `structure_comp` proves composition of
structure sheaf transport by naturality of the maps on opens. Precomposing
with the cokernel projection gives `transport_comp`, the analogous law on
quotients. Evaluating at the top open gives the composition law on sections.
For compatible endomorphisms of the two arrows \(\xi,\xi'\), the composites
with the comparison square agree in either order. `sections_equivariant`
applies the composition law to both and obtains
\(E(1\otimes Tm)=T'E(1\otimes m)\) for the two defect maps.
