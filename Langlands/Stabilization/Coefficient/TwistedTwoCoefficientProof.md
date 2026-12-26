# Proof of the two twisted coefficients in degree two

`Langlands.Stabilization.Coefficient.twistedTwoCoefficient` proves
[`TwistedTwoCoefficientStatement`](TwistedTwoCoefficient.md): Arthur,
*The Endoscopic Classification of Representations*, (3.2.6), p. 137, on
both kinds of elliptic representative of §1.2, printed pp. 9–12, for the
twist of GL₂. For every number field $F$ there is a pinned twist $R$. For
each pinned $R$ the symplectic datum `R.D` has global data with
`EvenGLCoordinates`, and all such data have barred centre order one, outer
order one and coefficient $1/2$. For each open subgroup $U$ of index two
there is a representative $D$ of the nonsplit orthogonal datum. Each such
$D$ has global data with `TwistedTwo.Coordinates`, and all such data have
barred centre order one, outer order two and coefficient $1/4$.

The theorem applies the reduction `TwistedTwo.of_evenGL` to three proved
results:

- [`evenGLCoefficient`](EvenGLCoefficientProof.md), the proof of
  `EvenGLCoefficientStatement`, for the pinned twist and its symplectic
  values;
- [`evenGLCentres`](EvenGLCentresProof.md), the proof of
  `EvenGLCentresStatement`, for global data with the scalar and sign
  coordinates;
- [`kerOneFacts`](KerOneProof.md), the proof of `KerOneStatement`, for
  the localization kernels.

`of_evenGL` also uses [`twistedTwoDatum`](TwistedTwoDatumProof.md), the
proof of `TwistedTwoDatumStatement`, for the geometry of the orthogonal
representative. The lemmas below are in the namespace
`Langlands.Stabilization.Coefficient.TwistedTwo`. They use the auxiliary
lemmas of `TwistedTwoDatumProof` from the namespace
`Langlands.Stabilization.Coefficient.TwistedTwoDatumProof`. In particular
$d$ is the doubled graph, $T(t)=d(\operatorname{diag}(t,t^{-1}))$, and
`dual_iff` and `centre_eq` identify the centre of the dual of $D$ with the
image of $T$.

## The quadratic centre

For $U$ of index two, `lattice` is the action on $\mathbb Z$ by the
identity on $U$ and negation off $U$. The index-two multiplication rule
makes this a representation. Evaluation at the integer one distinguishes
the two actions, so its kernel is $U$ (`lattice_ker`). Since $U$ is open,
the action is smooth.

The torus parameter $t\mapsto T(t)$ identifies $\mathbb C^\times$ with the
centre of the dual of $D$ (`centreParam`). It is injective because both
the torus and $d$ are injective. It is continuous, and the upper left
matrix entry makes its inverse continuous (`param_cont`,
`inv_param_cont`). `evalT` takes the element with parameter $t$ to the
homomorphism $m\mapsto t^m$. For the topology required by `CentreModel`,
every coordinate is continuous, and evaluation at one followed by the
parameterization gives a continuous left inverse. This proves
`eval_inducing`.

`torusModel` is the resulting `CentreModel` of the torus over a projection
equal to the identity. A lift over $U$ centralizes the torus. A lift over
the other coset contains the reflection, which inverts $t$, and the
lattice action changes $m$ to $-m$. Thus the simultaneous action preserves
evaluation. `coordinates_exist` takes global data for `R.D` with
`EvenGLCoordinates` and an elliptic $D$. It keeps the ambient centre,
projection, cocycle and twist data and replaces the endoscopic centre by
`torusModel`. The coordinates are the identity of $\mathbb Z$ on the
torus and the scalar coordinate of the symplectic data on the ambient
centre.

## The factors

`EvenGLCoefficientStatement` in dimension two gives `SimpleValues` for
every pinned $R$ and all global data with `EvenGLCoordinates`. Of these
values, `TwistedTwo.Values` with outer order one and value $1/2$ keeps
the two kernel orders, $k$, the component order $2$ of $\kappa_G$, the
barred centre order, the outer order and the value $1/2$ of
`arthurCoefficient`.

In the orthogonal case, `torus_values` applies the cyclic case of
`KerOneStatement` twice. The ambient action has kernel the whole Galois
group, so its quotient has one element. The torus action has kernel $U$,
so its quotient has two elements and is cyclic. Consequently both
localization kernels have one element and $k=1$. The component order two
comes from the symplectic values of any global data with
`EvenGLCoordinates`. `TwistedTwoDatumStatement` supplies ellipticity,
barred centre order one and outer order two. Substitution in
`arthurCoefficient` gives $2^{-1}\cdot1\cdot1^{-1}\cdot2^{-1}=1/4$.

## Assembly

`of_evenGL` takes a pinned twist from the dimension-two part of
`EvenGLCoefficientStatement`. For a pinned $R$, `EvenGLCentresStatement`
with $n=2$ gives global data $A$ with `EvenGLCoordinates`, and the
symplectic values follow as above. For $U$ open of index two,
`twistedTwoDatum` gives a representative and, for every representative
$D$, ellipticity, barred centre order one and outer order two. Then
`coordinates_exist` gives global data with `TwistedTwo.Coordinates`, and
`torus_values` evaluates every such datum.
