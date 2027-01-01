# Tests on the stable parameter of an ordinary prenorm

`ParameterTestsStatement` compares tests in the coordinates of
`ParameterPairs`. It takes `ParameterEllipticityStatement` and
`CentralCharacterStatement` as inputs. Throughout, references are to
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2. The first tests apply to every positive parameter $p$, whether
or not a rational class realizes it. Write $x=\Phi([p])$.

## Centres

For any supplied rational cocharacter system, `FixedCentre` cuts out the
kernels of the roots active at $\mu_p$ and takes fixed vectors for
$\omega_p(\sigma)\sigma$. The norm root takes the value $-1$ in type 3
and $1$ otherwise for a root to be active. Ellipticity of $x$ is equality
of this subspace with `ambient`, the simultaneous Weyl and Galois fixed
subspace (VII.1.1, pp. 749–751). This compares the centre test. At an
archimedean completion the elliptic-torus condition of VII.1.2 (4) must
still be distinguished from (5), as in VII.1.4, pp. 756–757.

Membership of $x$ in `centralClasses` is equivalent to `CentralPoint`
for $\mu_p$. It must be the conorm of a central torus point and satisfy
$\sigma\mu_p=\operatorname{centralTwist}(D,\sigma)\mu_p$. The equation
accounts for the moving origin. The Weyl action fixes these central
images, so one can test the given representative. `reindex` transports
classes along equality of the model with the source coordinates of a
coefficient system, and `reindexMu` and `reindexW` do so on points and
Weyl elements. After this identification, exceptionality requires exactly
`Triplet.Particular` and `CentralPoint` (VII.3.3, p. 790). The particular
triplets are those specified in `ExceptionalParameters`.

## Places outside the finite set

`GoodOrbit` tests (nr1) and (nr2) of VII.1.6, pp. 760–761, at each finite
place outside $V$. For every presentation of every Weyl translate of the
restricted point, the norm value $z$ must be a unit. So must $z-1$ when
nonzero, and likewise $z+1$ when nonzero in types 2 and 3. With locally
constant Galois action on each local Weyl element, this is equivalent to
`Outside.Good` on the transported $x$. Transport of pairs by Weyl elements
accounts for the entire orbit in the test.

Given the level charts and `Outside.Criterion` of `LevelComparison`,
`Outside.GoodLevel` is equivalent to `GoodOrbit` together with `LevelTests`.
The latter checks the integral orbit of VII.1.5, p. 760, and membership of
the restricted inertia values in the connected Weyl group at the restricted
point. These are (nr3) and the form of (nr4) before positive normalization.
The geometric intersection criterion of VII.1.6 is an input here.

## Rational classes and characters

`withClasses` installs the global embedding of `ParameterClasses` in the
coefficient system, keeping its other fields. For characters on this
system satisfying `RationalComparison`, take a rational semisimple point
$\eta$. Admissibility at $\Phi(\chi_{\rm ord}([\eta]))$, transported to
the source coordinates, is equivalent to triviality of the ambient
character on the adelic twisted centre and of its pullback on the adelic
centre of the connected centralizer of $\eta$. This uses the local centre
identifications with character values supplied by `RationalComparison`
at every place, including the infinite places. See VII.1.2, p. 756,
VII.1.9 (3), p. 768, and VII.3.7 (4), p. 794. The comparison concerns
the character condition itself and does not assert nonvanishing.
