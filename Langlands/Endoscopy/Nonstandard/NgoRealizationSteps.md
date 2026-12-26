# Steps of the Laurent realization by Ngô's local pairs

`LaurentRealizationStatement` of [NgoRealization](NgoRealization.md) asks for unramified
Laurent families at the full Levi pair whose stable values, for every choice of centralizer
measures and at every pair of paired integral regular parameters, are one common multiple of the
two stable Lie integrals of a local pair of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Théorème 1.12.7 (the structure `Langlands.Ngo.Nonstandard.LocalPair` of
[LocalPair](../../Ngo/Nonstandard/LocalPair.md)). This module splits that assertion into a
statement about one family and three statements comparing the two sides, and states
`LaurentRealizationStepsStatement`: the four together give `LaurentRealizationStatement`. All
declarations are in `Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures`. The module
proves none of the five statements.

Throughout, $k$ is a finite field, $F = k((t))$ carries the valuation
`LocalField.Laurent.valuativeRel`, $\mathcal O = k[[t]]$ is its valuation ring `𝒪[F]` and $K$ is
the separable closure of $F$.

## Definitions

- `laurent_mem_integers` identifies `𝒪[F]` with the ring of the $t$-adic valuation
  `Valued.v`, both being the elements of valuation at most one.
- `laurentAlgebra k` is the $k$-algebra structure on $\mathcal O$ by constant power series,
  obtained from `LocalField.Laurent.coefficientInclusion`. It is the structure used for
  `Spec.algebraMap k 𝒪[F]` in the statements below and in a local pair over $k((t))$.
- `laurentPoint k` is the generic point `Spec.algebraMap 𝒪[F] F` of the disc. With it,
  `geometricTest (laurentPoint k) K` is the geometric generic point $\operatorname{Spec} K$ over
  $\operatorname{Spec}\mathcal O$, on which the frames of an unramified torsor are taken.
- `toralPointMorphism X`, for a toral point `X : ToralPoint D K`, that is a $\mathbb Z$-linear
  map $X : X^*(D) \to K$, is the $K$-point of the split Cartan space
  `toralSpace k D.X` $= \operatorname{Spec}\operatorname{Sym}_k(k \otimes X^*(D))$, pulled back
  to $\mathcal O$, at which the linear function of a character $\chi$ takes the value $X(\chi)$.
  The $k$-algebra structure on $K$ is the composite $k \to \mathcal O \to F \to K$.
- `toralDiscriminantFactor X`, for a toral point over the separable closure of a
  nonarchimedean local field $F$ with residue cardinality $q$, is
  $q^{-v/2}$, where $v$ is the valuation (`LocalField.algebraicExtensionAddValuation`, normalized
  on $F$) of the product `X.rootProduct` $= \prod_\alpha X(\alpha)$ over all roots, both signs
  included. For a regular $X$ this is $|D(X)|^{1/2}$ for the normalized absolute value, where
  $D(X) = \prod_\alpha \alpha(X)$ is the discriminant. The value $v = \infty$ (that is, $X$ not
  regular) is replaced by $0$, so the definition gives $1$ at such $X$, whereas $|D(X)|^{1/2} = 0$
  there.

## The one-sided realization

`LaurentHalfStatement` concerns one based datum $D$ with an action
$\sigma : \Gamma \to \operatorname{Aut}(D)$ of a finite group preserving the simple roots, a Levi
subset $S = $ `Set.univ` (`IsLevi D σ S`), a finite field $k$ with `GoodCharacteristic k D.base`,
an unramified quotient $\pi$ of the Galois group of $k((t))$ onto $\Gamma$, a real frame $e$, an
induced diagram $R$ of the trivial root induction and the characteristic $p$ of $k((t))$, with
`GroupGoodAt D σ p` and $p \nmid |\Gamma|$. It also takes:

- an étale right torsor $P$ over $\operatorname{Spec}\mathcal O$ for $\Gamma$ (`EtaleRightTorsor`)
  with a frame $q$ over the geometric generic point on which an element $\tau$ of the Galois group
  acts by the constant $\pi(\tau)$ (`LocalModel.galoisOver`), as provided by
  `LocalModel.exists_unramifiedTorsor` for the identity of $\Gamma$;
- a toral twist $M$ along $P$ for $\sigma$ (`ToralTwist`) and a twisted Weyl scheme $W$ of $M$.

It asserts that there is an unramified `StableLieFamily` $U$ with `U.A = R` such that for every
measure system $m$ (`StableLieFamily.MeasureSystem`), every integral regular parameter $b$, every
toral point $X$ and chart $C$ of `U.withMeasures m` at $b$ and $X$, and every Haar measure $dt$ on
the rational points of the chart torus $C.T$ with `(U.withMeasures m).Uses C dt`, there are:

- an $\mathcal O$-point `section₀` and an $F$-point $c$ of the twisted base `M.base`, with $c$ the
  restriction of `section₀` to the generic point and regular (`c.left ⁻¹ᵁ M.regular = ⊤`), such
  that the lift `M.space.chart q (toralPointMorphism X)` of $X$ in the frame $q$ covers $c$;
- a cameral torus $J$ over $c$ (`ToralTwist.CameralTorus W c`), a stable Lie orbit
  `s : ReductiveLieOrbit J.group` with a pinned description `PinnedOrbit M s`, a lattice chart
  $L$ of $J$ at the pointing $(q, \text{lift of } X)$ (`chartAt`) and an isomorphism
  $\varphi : C.T \cong J$ such that `L.char` is the character coordinate
  `(U.withMeasures m).coordinates C` of the chart followed by pullback along $\varphi^{-1}$
  (`chartPullback`);
- the Haar measure $dt' = \varphi_* dt$ on the rational points of $J$, with
  $$ (U.\mathrm{withMeasures}\ m).\mathrm{stable}(b) = |D(X)|^{1/2} \cdot s.\mathrm{orbital}(dt'), $$
  the factor being `toralDiscriminantFactor X`.

The intended construction twists the split pinned group of $D$ over $k$, base changed to
$\mathcal O$, by $P$ through the pinned lift of $\sigma$, as in the local models of
[LocalModel](../Weighted/LocalModel.md), and builds the family on the generic fibre of this twist
with its integral model; the frame $q$ gives the pinning over $K$, so the representative of $b$
is conjugate over $K$ to the pinned toral element with coordinates $X$. The descended Chevalley
map (`ToralTwist.exists_pinnedPair`) sends the integral representative to `section₀`, the
centralizer of the representative is the cameral torus over its characteristic parameter, and $s$
is the stable Lie integral of the integral Lie test on this group for the mass-one measure on the
integral points, that is, `s` is this orbit and `s.orbital dt'` is its stable integral for the
transported measure. At the full Levi subset the stable recursion of the family has a single node and
the Arthur weight is one, so the stable value is the sum over the rational classes of the orbit of
the discriminant-weighted orbital integrals of the lattice test. Stable conjugates have the same
discriminant, which is $|D(X)|$, and the measures used by the family on the centralizers are the
transports of $dt$, as are those of the stable Lie integral.

## The pairing statements

- `PairedFrameStatement`: for toral twists $M, N$ along a common torsor for actions $a, b$ on the
  two based data of an isogeny $\psi$ with `GoodResidueCharacteristic ψ k`, and isomorphisms
  $g, h$ of the Cartan and characteristic spaces with `IsPairedTwistIso ψ M N g h`, the lift in a
  frame $q$ of a toral point $X$ is carried by $g$ to the lift of any toral point $Y$ with
  `PairedPoint ψ X Y`. In the frame, $g$ is induced by the split comparison $t$ of
  [ToralDescent](../../Ngo/Nonstandard/ToralDescent.md), which sends the linear function of a
  character $x$ of $B$ to that of $y$ whenever $\psi^*(x) = y$ rationally; since the residue
  characteristic does not divide the lattice indices, a multiple $nx$ with $n$ a unit in $k$ has
  an integral image $y_n = \psi^*(nx)$, and `PairedPoint` gives $n\,Y(x) = X(y_n)$.
- `PairedDiscriminantStatement`: at the full Levi pair (`M.first = Set.univ`,
  `M.second = Set.univ`), with `GoodResidueCharacteristic ψ k`, paired toral points $X, Y$ over
  $K$ with $X$ regular have the same discriminant factor. The rational pullback carries each root
  line of $B$ to a root line of $A$ (`LeviPair.roots`), the scale is a unit at $p$ because the
  lattice indices are prime to $p$ and root pairings are integral, so $Y(\beta)$ and $X(\alpha)$
  differ by a nonzero element of the prime field for corresponding roots.
- `PairedHaarTransportStatement`: over any nonarchimedean local field, if two Haar measures on the
  rational points of commutative affine group schemes $T, U$ are paired (`PairedHaar ψ e d`) in
  character coordinates $e, d$, and their images under isomorphisms $\varphi : T \cong T'$ and
  $\varphi' : U \cong U'$ are Haar measures, then these images are paired in the transported
  coordinates. The Haar property of the images is a hypothesis because the statement assumes no
  finiteness of $T$ and $U$ that would make their rational points topological groups. A representative $f : T \to U$ of a multiple of $\psi^*$
  becomes $\varphi^{-1} f \varphi'$, and matching on a compact open subgroup is preserved by the
  topological isomorphisms on rational points.

## How the steps combine

`LaurentRealizationStepsStatement` asserts that `LaurentHalfStatement`, `PairedFrameStatement`,
`PairedDiscriminantStatement` and `PairedHaarTransportStatement` imply
`LaurentRealizationStatement`. The argument is as follows. Take the unramified torsor $P$ for
$\Gamma$ with its frame $q$ from `LocalModel.exists_unramifiedTorsor`, toral twists $M, N$ along
$P$ for the two actions of the common action $\rho$, twisted Weyl schemes for both, and the paired
isomorphisms $g, h$ given by `toralDescent` (the indices are units in $k$ by `pairedUnits`).
Apply `LaurentHalfStatement` to both sides with the same $P$, $q$, the diagrams $A_1$, $A_2$ and the
frames $e$ and $e$ followed by `realPush ψ`; this gives the families. At paired integral
parameters, `PairedAt` provides paired toral points $X, Y$, charts and paired Haar measures used
by both families, and `LaurentHalfStatement` gives the one-sided data. By
`PairedFrameStatement` and the quotient square of `ToralDescentStatement`, the characteristic
parameter of $Y$ is $c \gg h$, where $c$ is that of $X$; this uses that the projection from the
geometric generic point is an epimorphism. These data form a local pair over $k((t))$ with disc
$k[[t]] \cong \mathcal O$. The lattice charts at the lift of $X$ and at its image under $g$ form
`PairedCharts`, in which the transported measures are paired by
`PairedHaarTransportStatement`, so they satisfy `CameralHaar`. The common factor is the
discriminant factor of $X$, equal to that of $Y$ by `PairedDiscriminantStatement`.

## Sources

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.12.1–1.12.7 (pp. 23–25), defines the
paired twists and states the comparison of stable Lie integrals that `LocalPair` and
`MatchedLieIntegrals` formalize. Halleck-Dubé, *The weighted fundamental lemma for non-split
groups*, Definitions 17.3–17.4, Proposition 17.5 and Theorem 17.9 (pp. 172–174), state the paired
identity at the full Levi pair that `PairedLocalIdentity` expresses. Waldspurger, *L'endoscopie
tordue n'est pas si tordue*, works over a field of characteristic zero throughout (§1.1, p. 7);
§4.10 (p. 52) states the nonstandard fundamental lemma for the unramified Lie lattice tests, and
§4.11 (f) assumes it for the specified pair. The Laurent identity concluded here is an
equal-characteristic statement over $k((t))$; it supplies the input for a separate comparison of
fields toward that characteristic-zero hypothesis, which is not part of these statements. The
statements here are derived: they factor the step from Ngô's
theorem to the Laurent input through the construction of one side of a local pair from one
family and through three comparisons of the two sides, none of which these sources state in this
form.
