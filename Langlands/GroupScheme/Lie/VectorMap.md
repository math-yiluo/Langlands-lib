# Differentials of group homomorphisms and multiplication by scalars

For an affine group scheme `G` over `Spec R`, `universalVector G` is the
kernel element over `functionAlgebra G` corresponding to its identity
algebra map. Scaling this element by the image of $c\in R$ gives the
endomorphism `vectorScale G c`. Applying the dual-number differential
`targetMapLinear f` of a group scheme morphism $f:G\to H$ to this element
gives `vectorMap f` from the Lie scheme of $G$ to that of $H$.

`VectorMapStatement` states the affine point formulas for these morphisms
at every commutative $R$-algebra $A$. They send $x$ to $c_A x$ and
$\mathrm{d}f_A(x)$, respectively. The differential respects identities
and composition and commutes with scaling. Scaling by one is the identity,
and scaling by $ab$ is scaling by $b$ followed by scaling by $a$.
This module states these laws without proving them.

## Mathematical origin

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), §1.1, pp. 8–9, uses the affine Lie space, its algebra of
regular functions and scalar dilations for a split reductive group over a
field. See also §1.3.3, p. 11, for the Lie scheme of a twisted group, and
§2.1, p. 29, for the adjoint stabilizers. The source is
`ngo-2010-fundamental-lemma-published`, `Published - IHES 111 (2010).pdf`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The definitions and statement over arbitrary rings are derived from
`Lie.VectorScheme` and `Lie.KernelTargetMaps` by applying the represented
functor of points to its universal element.
