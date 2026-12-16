# Regular semisimple fibres and their transporters

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §1.4 and 1.4.1, pp. 12–13, defines the regular semisimple
locus by pulling back the discriminant complement and compares
centralizers inside a geometric fibre. Here the group is split and
pinned over a field $k$.

For a morphism $\chi\colon\mathfrak g\to\mathfrak c$,
`lieRegularSemisimple p χ` is the preimage of `toralRegular`.
For an actual characteristic map this open is invariant under any scheme
action realizing the adjoint action, by `IsCharacteristicMap.adjoint_hom`.
Given an affine point with characteristic $c$, the preimage of the open
is $D(c(\mathfrak D))$ on the test scheme, where $\mathfrak D$ is the
product of all roots. `regularSemisimple_iff_unit` uses the criterion
that a family of basic opens covers the spectrum precisely when the
generators span the unit ideal, applied to a singleton. For a conjugate
of a toral element this becomes the invertibility of the root product
at its toral coordinates, by adjoint invariance and restriction to the
torus. These tests allow any commutative $k$-algebra in the base universe.

`LieRegularSemisimpleStatement` makes two assertions under
`GoodCharacteristic` and `IsCharacteristicMap`.

* The regular semisimple open is contained in the regular open defined
  by stabilizer dimension for any scheme realization of the adjoint action.
* For every algebraically closed extension $K$ in the same universe and
  every $K$-point $c$ of the discriminant complement, there is a toral
  tangent vector with coordinates lifting $c$ whose conjugates contain
  all the $K$-points of the fibre. Its own characteristic is $c$ by
  `IsCharacteristicMap.toral_eq`, so the orbit is exactly this fibre
  on $K$-points.

The module states these assertions and proves consequences conditional
on them. `LieRegularSemisimpleStatement.conjugate` uses $ba^{-1}$ to
transport between points obtained from the toral vector by $a$ and $b$.
Given `ToralCentralizerStatement`, the lemma `commute_conjugate` proves
commutativity of stabilizer elements over any test algebra where such a
regular toral conjugate is given. Conjugation by $a^{-1}$ sends the two
elements into the image of the commutative torus and is injective.
Applying this calculation to the toral representative proves `commute`
on geometric fibres. If both $a$ and $b$ transport $x$ to $y$, then
$b^{-1}a$ fixes $x$, hence commutes with each $g$ centralizing $x$.
The lemma `conj_eq` deduces $aga^{-1}=bgb^{-1}$ on these geometric
points. The comparison here concerns points and does not construct a
descended group scheme.
