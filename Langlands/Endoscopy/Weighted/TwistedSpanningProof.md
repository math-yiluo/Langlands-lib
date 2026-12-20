# Spanning by character-equivariant distributions on finitely many orbits

The theorem `Langlands.Endoscopy.Weighted.OrbitalGerm.twistedSpanning` proves
[`TwistedSpanningStatement.{u, v, s}`](TwistedSpanning.md), the conjunction of

* `Langlands.HarmonicAnalysis.Distribution.StabilizerPositivityStatement`,
  proved by `Langlands.HarmonicAnalysis.Distribution.stabilizerPositivity`;
* `Langlands.HarmonicAnalysis.Distribution.CharacterSpanningStatement`,
  proved by `Langlands.HarmonicAnalysis.Distribution.characterSpanning`;
* `OrbitalSpanningStatement`, proved by
  `Langlands.Endoscopy.Weighted.OrbitalGerm.orbitalSpanning`.

No hypothesis is added; the universes of the group and of the space stay
independent in the first two parts. Throughout, $G$ is a locally compact,
σ-compact nonarchimedean group acting continuously on a locally compact,
totally disconnected Hausdorff space $X$, and $\omega:G\to\mathbf C^\times$
is a locally constant character. A distribution $D$ *transforms by*
$\omega$ when $D(f\circ(x\mapsto gx))=\omega(g)D(f)$ for every $g\in G$ and
every test $f$. The helpers of the first two parts are in the namespace
`Langlands.HarmonicAnalysis.Distribution.TwistedSpanningProof`.

## Positivity on stabilizers

`TwistedSpanningProof.stabilizer_positive`: let $G$ act transitively, let
$D\neq0$ transform by $\omega$, and let $gx=x$. We show that $\omega(g)$ is
a positive rational number.

1. *The open orbit of the kernel.* Since $\omega$ is locally constant, its
   kernel $N$ is an open normal subgroup. The orbit $W=Nx$ is the image of
   $N$ under $k\mapsto kx$. It is open by Mathlib's open mapping theorem
   for actions, `isOpenMap_smul_of_sigmaCompact`, which applies because $X$
   is a Baire space.
2. *The restriction is nonzero.* Let $F$ be $D$ composed with extension by
   zero from $W$. If $F=0$, then $D$ kills every test vanishing outside $W$
   (`FiniteOrbitVanishingProof.exists_extension_eq`). By
   `TwistedOrbitTestsProof.restrictOpen_preimage_eq_zero`, the open
   restriction of $D$ to every translate $k^{-1}W$ is zero. By transitivity
   these translates cover $X$, so `openRestrictionLocality` with the empty
   set gives $D=0$, a contradiction.
3. *Invariance under $N$.* As a subgroup, $N$ is nonarchimedean
   (`TwistedOrbitTestsProof.nonarchimedeanGroup_subgroup`), locally compact
   because it is open, and σ-compact because an open subgroup is closed
   (`Subgroup.isClosed_of_isOpen`, `IsClosed.sigmaCompactSpace`). It acts
   transitively and continuously on the open, hence locally compact, set
   $W$. Since $\omega$ is trivial on $N$,
   `FiniteOrbitVanishingProof.extension_dual_pushforward` shows that $F$ is
   $N$-invariant.
4. *The stabilizer preserves $W$.* For $k\in N$ we have
   $g(kx)=(gkg^{-1})x$ and $g^{-1}(kx)=(g^{-1}kg)x$, because $gx=x$, and
   $N$ is normal. So $g$ restricts to a homeomorphism $\sigma$ of $W$
   (`FiniteOrbitVanishingProof.restrictHomeomorph`), and
   `extension_dual_pushforward` gives
   $F(\varphi\circ\sigma)=\omega(g)F(\varphi)$ for every test $\varphi$ on
   $W$.
5. *Comparison of indicators.* A test function is a finite combination of
   indicators of compact clopen sets
   (`TwistedOrbitTestsProof.eq_zero_of_characteristic_eq_zero`). As
   $F\ne0$, there is a compact clopen $U\subseteq W$ with
   $F(\mathbf 1_U)\neq0$, and $U$ is nonempty. Its preimage
   $\sigma^{-1}(U)$ is compact, clopen and nonempty, and
   $\mathbf 1_U\circ\sigma=\mathbf 1_{\sigma^{-1}(U)}$. Hence
   $F(\mathbf 1_{\sigma^{-1}(U)})=\omega(g)F(\mathbf 1_U)$. The Library
   theorem `homogeneousIndicatorProportionality`, applied to $N$ acting on
   $W$, gives a rational $q>0$ with
   $F(\mathbf 1_{\sigma^{-1}(U)})=qF(\mathbf 1_U)$. Cancelling
   $F(\mathbf 1_U)\ne0$ gives $\omega(g)=q$.

`stabilizerPositivity` is this lemma at the universes of the statement.

## Spanning on finitely many orbits

`TwistedSpanningProof.exists_eq_smul_of_transforms`: on a transitive space,
if $E$ and $R$ transform by $\omega$ and $R\neq0$, then $E=cR$ for some
$c\in\mathbf C$. Indeed `TwistedOrbitTestsProof.transitive_test` gives one
test $f$ such that a distribution transforming by $\omega$ and vanishing on
$f$ is zero. Then $R(f)\neq0$, and $E-\frac{E(f)}{R(f)}R$ transforms by
$\omega$ and vanishes on $f$.

`TwistedSpanningProof.open_orbit_step`: let $C$ be closed and invariant, let
the orbit $Gy$ be relatively open in $C$ (that is, $V\cap C=Gy$ with $V$
open), and let $D$ be supported on $C$ and transform by $\omega$. View
$Gy$ as an open subset $O$ of the subspace $C$; with the induced action it
is a transitive space satisfying all the hypotheses above. As in the module
`Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTestsProof`,
`FiniteOrbitVanishingProof.exists_descent` gives a distribution on $C$
inducing $D$ (tests restrict onto $C$ by
`SchwartzBruhat.closedRestrictionSurjective`), and
`descent_pushforward` with `extension_dual_pushforward` show that its
restriction $D_O$ to $O$ transforms by $\omega$. If $D_O=0$, then $D$ is
supported on $C\setminus Gy$, because a test vanishing on $C\setminus Gy$
restricts to $C$ as an extension by zero from $O$. Two cases follow.

* If $\omega$ fails the positivity test at $y$, then $D_O=0$: otherwise
  `stabilizer_positive` on $O$ at the point $y$ would give positivity at
  $y$, since $y$ has the same stabilizer in $O$ and in $X$. So $D$ is
  supported on $C\setminus Gy$.
* If $R$ is supported on $C$, transforms by $\omega$ and $y$ lies in its
  support, then $R_O\ne0$: otherwise the open restriction of $R$ to $V$
  would vanish (the argument of the module
  `Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning`), and $y$
  would not lie in the support. By `exists_eq_smul_of_transforms`,
  $D_O=cR_O$, so $D-cR$ is supported on $C\setminus Gy$.

`TwistedSpanningProof.character_spanning` proves the spanning statement by
strong induction on the number of orbits of a closed invariant subset
$C\subseteq Z$, counted in the orbit quotient of $X$. If $C$ is empty, a
distribution supported on $C$ is zero and lies in the subspace $V$.
Otherwise `FiniteOrbitVanishingProof.exists_relOpen_orbit_of_finite_image`
gives a relatively open orbit $Gy\subseteq C$, and
`FiniteOrbitVanishingProof.remove_relOpen_orbit` shows that $C\setminus Gy$
is closed, invariant and has fewer orbits. If $\omega$ passes the
positivity test at $y$, the hypothesis supplies $L\in V$ supported on
$\overline{Gy}\subseteq C$, transforming by $\omega$, with $y$ in its
support. Then $D-cL$ is supported on $C\setminus Gy$, transforms by
$\omega$ and lies in $V$ by induction, so $D\in V$. Otherwise $D$ itself is
supported on $C\setminus Gy$ and induction applies directly.
`characterSpanning` is this lemma at the universes of the statement.

## Orbital quotients

Let `P : OrbitalSpace A p`, with test quotient $T$ = `P.test`, class map
$\pi$, and a set $U$ of functionals on $A.Q$.

* `OrbitalSpace.comp_test_transforms`: $\tau\circ T$ transforms by
  `P.ω`, by the field `transforms`.
* `OrbitalSpace.comp_test_injective`: $\tau\mapsto\tau\circ T$ is
  injective, because $T$ is surjective (field `onto`).
* `OrbitalSpace.geometricAt_le_span`: if `P.CoversFiber c U`, the local
  dual `geometricAt A (classFilter p c)` lies in the span of $U$. For
  $\tau$ in the local dual, `OrbitalSpace.fiberSupport` with $S=\{c\}$
  shows that $\tau\circ T$ is supported on the fiber $\pi^{-1}(c)$, which
  is closed, invariant (since $\pi$ is) and has finitely many orbits
  (field `finite`). Apply `character_spanning` to this fiber with the
  subspace of compositions $\sigma\circ T$, $\sigma\in\operatorname{span}U$.
  The generators are the compositions $\tau'\circ T$ with $\tau'\in U$
  supplied by `CoversFiber`; they transform by `P.ω`. Hence
  $\tau\circ T=\sigma\circ T$ for some $\sigma$ in the span, and
  injectivity gives $\tau=\sigma$.
* `OrbitalSpace.mem_span_of_onFiniteOrbits`: if $U$ covers every fiber,
  each $\tau$ satisfying `OnFiniteOrbits` lies in
  `geometric A (classFilter p)` by `OrbitalSpace.finiteOrbitSupport`, the
  sum over $c$ of the local duals. Each summand lies in the span of $U$.

`orbitalSpanning` assembles the two assertions.

## Provenance

The statement's page gives the source, Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1 (2016), I.5.1 pp. 119–120 and
II.2.1 pp. 259–260. The proof above is an internal derivation from Library
results: the positivity comparison uses `homogeneousIndicatorProportionality`
(module `Langlands.HarmonicAnalysis.Distribution.HomogeneousPositivityProof`);
the induction and the restriction to a relatively open orbit follow the
modules `Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning` and
`Langlands.HarmonicAnalysis.Distribution.TwistedOrbitTestsProof`, with the
invariant generators of the former replaced by generators transforming by
$\omega$ and by the vanishing of the restriction when positivity fails; the
passage to orbital quotients uses the module
`Langlands.Endoscopy.Weighted.OrbitalSupportProof`.
