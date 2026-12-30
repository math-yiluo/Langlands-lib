# Reducing the twisted character assertion to local density

Work over a nonarchimedean local field of characteristic zero. Write $G$ for
rational points, $\theta$ for the automorphism on points, and
$C_x(y)=x^{-1}y\theta(x)$. All orbit closures use the local field topology.
The three propositions in `TraceCriterion` separate geometric specialization,
local analysis, and the passage to the trace assertion `Characters`.

## SemisimpleSpecialization

For a connected reductive group with the indicated affine and finite type
hypotheses and an automorphism of finite geometric outer order, the closure of
every $\{C_x(p):x\in G\}$ contains an $s$ for which the twisted adjoint
differential is a semisimple linear map. This uses only a linear criterion
at the limit. It does not require a choice of geometric Borel pair.

## AdmissibleLocalDensity

Fix a `SourceSpace` and assume `AdmissibleCharacter`, so $\omega$ is unitary
and trivial on the fixed part of the center. Suppose a distribution $T$ satisfies
$T(f\circ C_x^{-1})=\omega(x)T(f)$ for every $x,f$. Assume there is a compact
open subgroup $K$ such that
$$
  (\forall g\in G,\ f*1_{gK}=0)\quad\Longrightarrow\quad T(f)=0.
$$
The functions $1_{gK}$ form the coset basis of compactly supported functions
on $G/K$ when indexed by distinct cosets. Thus the condition says that $T$
vanishes on the kernel of the convolution action on this space. For example,
if for each $g$ some $h\in gKg^{-1}$ acts by a scalar other than one on $f$
under right translation, then $f*1_{gK}=0$ for every $g$. Indeed, replacing
$y$ by $yh$ in the convolution integral preserves Haar measure and the factor
$1_{gK}(y^{-1}z)$, and scales the other factor.

The conclusion is that each $s$ as in the linear criterion has an open
neighborhood $U$ and a function $d$ integrable on $G$ such that
$T(f)=\int_G f(y)d(y)\,dy$ for every Schwartz–Bruhat function supported
in $U$. Only the values of $d$ on $U$ matter in this identity.

## CharacterReduction

The implication from these two assertions to `Characters` concerns all
`TemperedOmega` representations in the specified universe. The convolution
hypothesis is designed to use a common compact open stabilizer of a finite
family of generators. Specialization lets one move any point into a neighborhood
of local density. The desired conclusion includes a representative with
pointwise $\omega$-covariance on the regular set and integrability after
multiplication by any test function. The implication assumes no local
constancy of the densities on the regular set.

## Mathematical origin

Clozel, *Characters of non-connected, reductive p-adic groups*, §§3.2–3.4,
pp. 153–156, treats admissibility of characters (Lemma 4), integrability at
semisimple points (Theorem 2), and semisimple points in closed invariant sets
(Lemma 8). These motivate the separation above. The rational twisted action,
the differential criterion and the convolution hypothesis for scalar-equivariant
distributions are derived formulations. They require their own justification.
Waldspurger, *La formule des traces locale tordue*, §2.5, pp. 36–37, (2),
gives the character-theoretic motivation for the conclusion with $\omega$.
With the pullback convention here the map on the test variable is
$y\mapsto xy\theta(x)^{-1}$.
