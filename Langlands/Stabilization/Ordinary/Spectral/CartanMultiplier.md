# Cartan multipliers on infinitesimal characters

Arthur, *A stable trace formula III*, §4, pp. 44 and 46, uses a Weyl-invariant
Euclidean structure on the real Cartan subspace $\mathfrak h_Z$. Parameters
are taken modulo the annihilator of this subspace. The norm of the imaginary
part indexes the distributions. This module derives a realization of these
coordinates and the multiplier scalar from `CartanFrame` in
`Langlands.TraceFormula.Ordinary.Radius` and the positive-exponent transform
`laplace`. The Lie algebra can in particular be the one used in
`ArchCartanFrame`.

## Real coordinates and Weyl action

Fix a frame $C$ with basis $b_i$ of the split Cartan subalgebra $H$ of a
complex Lie algebra. `RealSpace` is $\mathbb R^n$ with the Euclidean norm,
identified with the real span of $b_i$. `imaginary` sends a complex parameter
$\Lambda\in H^*$ to $I(\Lambda)=(\Im \Lambda(b_i))_i$. This real linear
map is onto by prescribing purely imaginary values on the basis. Its norm
at $\Lambda$ is `parameterRadius`.

By the `weyl` condition of the frame, if $I(\Lambda-\Gamma)=0$ then also
$I(w(\Lambda-\Gamma))=0$. Hence $I(\Lambda)\mapsto I(w\Lambda)$ is
well defined. `weylIsometry` constructs this real linear isometry by choosing
lifts, then uses finite dimensionality to make it an equivalence.
`weylIsometry_mul` verifies the multiplication law on lifts.

`functional` is the real linear functional with complex values
$$
 F_\Lambda(v)=\langle I(i\Lambda),v\rangle+i\langle I(\Lambda),v\rangle.
$$
These are the real and imaginary coordinates of evaluation on
$\sum_i v_i b_i$. The Riesz isometry gives `norm_im_functional` and
recovers both coordinate vectors, proving injectivity by the basis property.
The isometry constructed above acts on both vectors because $w$ is complex
linear. Preservation of inner products gives
$F_{w\Lambda}(\rho_w v)=F_\Lambda(v)$.

## Restriction and the scalar

A linear isometry $\iota:E\hookrightarrow\mathbb R^n$ supplies the subspace.
`restricted` is $F_\Lambda\circ\iota$. Its imaginary norm is at most the
full radius by the operator norm bound. For complete $E$, equality holds
if $I(\Lambda)$ belongs to the image, by transporting its representing
vector back through $\iota$. An equivariant isometric action on $E$ gives
`restricted_weyl`.

For the finite-dimensional Lie algebra and finite-dimensional $E$,
`multiplier` evaluates $L_f(F_\Lambda\circ\iota)$ at the representative
selected by `CartanFrame.parameter` for the character of the enveloping
centre. For an invariant $f$, `multiplier_eq` allows any Harish-Chandra
parameter of this character. The proof uses `harishChandraParameter_orbits`
and an isometric change of variables. `multiplier_eq_of_restricted_eq`
then gives equality of the scalars for characters with representatives
agreeing on $E$. This describes the scalar only. The choice of the subspace
and its identification with $\mathfrak h_Z$, and realization by operators on
Hecke tests, are separate from this calculation.
