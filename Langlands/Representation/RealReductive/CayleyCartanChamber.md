# A chamber test for Cartan normalizers

Let $G$ be of inner type, $\mathfrak h$ a real Cartan subalgebra and
$g\in G$ a normalizer of $\mathfrak h$. Let $x$ be a real linear functional
on the space of real-linear complex-valued forms on $\mathfrak h$. Suppose
$$
x(\alpha)\,x(\alpha\circ\operatorname{Ad}(g)|_{\mathfrak h})>0
$$
for every Cartan root $\alpha$. Then `adjoint_eq_of_root_signs` says that
$\operatorname{Ad}(g)$ fixes the Cartan pointwise. The signs here come from
one linear functional, so the hypothesis includes regularity on the roots.
The result allows noncompact Cartans.

## Reflection argument

For a split Cartan $H$ in a finite-dimensional complex Lie algebra, let $V$
be its complex dual. `ReflectionRoot.rootWall` evaluates a member of the real
dual of $V$ on a root. This uses roots in place of the coroot evaluations
in `RegularReflectionOrbit`. Let the reflection group act on that real
dual by precomposition with inverse elements. The normalized reflection
negates its own evaluation. On its wall it fixes every other evaluation,
since the Cartan integers in the reflection formula are real. Proportional
walls give proportional roots. The product of their reflections fixes this
line and differs from the identity by a map into the line, so finiteness
forces it to be the identity. The conjugation formula for normalized
reflections and the corresponding transport of coroots identify the pulled
back walls. These facts give a `ReflectionArrangement`.
`ReflectionGalleryStabilizer` applied to the inverse element proves
`eq_one_of_root_signs` when the signs before and after agree strictly.

## Passage to real Cartans

Extend the real Cartan forms to the complex Cartan slice. By
`RepresentsCartanCharacter.conj` in `CartanCharacterPullback`, pullback by
$g$ preserves the infinitesimal character. Hence by
`cartanSliceParameterCharacter_eq_iff` every form has the same image under
pullback as under some complex Weyl element. There is a single element
working on all forms, since the kernels of the differences of these linear
maps cover the space and finitely many proper real subspaces cannot do so.

The slice extension is an equivalence and every normalized reflection root
comes from a Cartan root by the root-space argument of `CompactCartanRegularOrbit`.
Thus the functional transported along this equivalence satisfies the sign
hypothesis for the complex Weyl element. It is the identity by the reflection
argument. Finally real linear forms, viewed as complex-valued forms, separate
Cartan vectors.
