# Transport of paired Haar measures along isomorphisms of tori (proof)

`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.pairedHaarTransport` proves
`PairedHaarTransportStatement` of [NgoRealizationSteps](NgoRealizationSteps.md).

## Statement

Let $F$ be a nonarchimedean local field, $\psi$ an isogeny of based root data $A \to B$, and
$\varphi : T \cong T'$, $\varphi' : U \cong U'$ isomorphisms of commutative affine group schemes
over $F$. Let $e$ and $d$ be character coordinates of $T$ and $U$ over the separable closure, and
transport them to $T'$ and $U'$ by pullback along $\varphi^{-1}$ and $\varphi'^{-1}$
(`chartPullback`). If Haar measures $\mu$ on $T(F)$ and $\nu$ on $U(F)$ satisfy
`PairedHaar ψ e d μ ν`, and their images $\varphi_*\mu$ and $\varphi'_*\nu$ are Haar measures, then
the images satisfy `PairedHaar` in the transported coordinates.

## Proof

Write $a, a^{-1}, b, b^{-1}$ for the maps on rational points induced by $\varphi, \varphi^{-1},
\varphi', \varphi'^{-1}$. They are continuous (`continuous_rationalPoints_map`) and mutually
inverse, because `CommGroupScheme.groupHom` turns the identities $\varphi\varphi^{-1} = 1$ into the
corresponding identities of group scheme morphisms.

`PairedHaar ψ e d μ ν` provides an integer $n$ prime to the residue characteristic, a morphism
$f : T \to U$ representing $n\,\psi^*$ in the coordinates $e, d$ (`RepresentsMultiple`), and an
open subgroup $V$ of $T(F)$ that is compact, on which $f$ is injective with open image, and with
$\mu(V) = \nu(f(V))$. Take the same $n$ and the morphism
$f' = \varphi' \circ f \circ \varphi^{-1} : T' \to U'$.

- To verify `RepresentsMultiple`, work after base change to the separable closure. For a
  character $y$ of $B$, the transported coordinate is $d(y) \circ (\varphi')^{-1}$.
  Its pullback along $f'$ is $d(y) \circ f \circ \varphi^{-1}$ by functoriality of base
  change and cancellation of $(\varphi')^{-1} \circ \varphi'$. Precomposing with $\varphi$
  and applying $e^{-1}$ gives $e^{-1}(d(y) \circ f)$, the expression for $f$.
- `MatchesHaar`: the two measures are Haar by hypothesis. Take $V' = (a^{-1})^{-1}(V) = a(V)$.
  It is compact as the image of $V$, the map $f'$ on points is $b \circ f \circ a^{-1}$, hence
  injective on $V'$, and $f'(V') = (b^{-1})^{-1}(f(V))$ is open. Finally
  $(\varphi_*\mu)(V') = \mu(a^{-1}(V')) = \mu(V)$ and
  $(\varphi'_*\nu)(f'(V')) = \nu(b^{-1}(f'(V'))) = \nu(f(V))$, using that $a$ and $b$ are
  measurable for the Borel structures and that the sets involved are open.
