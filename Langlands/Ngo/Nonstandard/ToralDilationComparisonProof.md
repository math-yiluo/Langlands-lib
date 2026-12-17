# Dilation and the paired quotient square

`Langlands.Ngo.Nonstandard.toralDilationComparison` proves
[`ToralDilationComparisonStatement`](ToralNaturality.md). Write $P_A$ for
functions on the Cartan space, $C_A$ for its invariant subalgebra and
$\pi_A$ for the quotient map, and use the analogous notation for $B$.
The given algebra comparisons $t:P_B\to P_A$ and $c:C_B\to C_A$ induce
[isomorphisms](ToralSchemes.md) $\tau$ and $\nu$ in the opposite direction.
The proof uses the `linear` and `equivariant` laws of the two supplied
[dilations](../ToralDilation.md).

## Cartan spaces

For an $R$-algebra $D$, a point $p:P_A\to D$ and $a\in D$,
`dilate_comp` proves
$$
 (a\cdot p)\circ t=a\cdot(p\circ t)
$$
where the operation is `dilateToralPoint`. The second index $m_2$ is a
unit in $R$ and hence in $D$. By the
[intersection test](ToralScalarComparisonProof.md) it suffices to check a
character $x$ with integral pullback $y$. Both maps take its linear form
to $a\,p(\ell_A(y))$ by `IdentifiesLinear` and `dilateToralPoint_linear`.

For $a$ a unit, `cartan_equivariant` applies `ToralDilation.linear` on
both sides and uses contravariance of relative spectrum to interpret this
calculation as $\tau(a\cdot p)=a\cdot\tau(p)$. The passage from affine
tests to every test scheme is `equivariant_of_affine`. Precompose with
any affine test, use naturality of the actions and identify the two
pulled-back points with a unit and an algebra map by
`Gm.affinePointsEquiv` and full faithfulness of `algSpec`. The resulting
equalities determine the morphisms by `AffinePoints.over_hom_ext`.

## Characteristic spaces

Taking relative spectra of `RestrictsToInvariants` gives the identity
$\nu\circ\pi_A=\pi_B\circ\tau$ in `cover_square`. For a point of the form
$\pi_A(p)$, equivariance of both quotient maps and the Cartan calculation
give
$$
 \nu(a\cdot\pi_A(p))=\pi_B(\tau(a\cdot p))
 =\pi_B(a\cdot\tau(p))=a\cdot\nu(\pi_A(p)).
$$

To remove the lift, `equivariant_of_lifts` uses the universal pair as in
[the proof of uniqueness of dilation](../ToralDilationProof.md). Take the
unit $U$ and the constant inclusion $C_A\to C_A[U^{\pm1}]$. Extending
coefficients along $i:C_A\hookrightarrow P_A$ preserves $U$ and turns the
second member into the restriction of $P_A\to P_A[U^{\pm1}]$. Thus the
pair over $P_A[U^{\pm1}]$ has a Cartan lift. By naturality the two values
on the universal pair become equal there.

`cancel_laurent` recovers equality over $C_A[U^{\pm1}]$. Indeed, for each
function of $C_B$ and each exponent, the two coefficients have the same
image under $i$, hence coincide. Full faithfulness gives equality of the
two morphisms. Evaluation with any $C_A\to D$ and $U\mapsto a\in D^\times$
now gives the affine identity, and `equivariant_of_affine` gives the
identity on all tests. Only the universal pair after extension of
coefficients needs a lift.
