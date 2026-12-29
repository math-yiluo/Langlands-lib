# A preserved maximal torus enclosing a strongly regular centralizer

Labesse, *Stable twisted trace formula: elliptic terms* (J. Inst. Math. Jussieu
3, 2004), Lemma II.1.1 (printed p. 483) and the first step of the proof of
Proposition III.3.4 (printed p. 501): if $p\alpha$ is strongly regular and
semisimple, its full centralizer lies in a maximal torus defined over the ground
field whose geometric fibre is the torus of a Borel pair preserved by
$\mathrm{Ad}(p\alpha)$.

Let $G$ be a group scheme over a field $F$, $\alpha$ an automorphism of $G$ and $p$
a rational point. Write $\bar F$ for the algebraic closure and $\mathrm{Ad}(p\alpha)$
for `adjointAt α p`. A `PreservedEnclosingTorus α p` consists of

- a maximal $F$-torus $t : T \to G$ (`T`, `t`, `maximal`);
- a Borel pair $(b, t')$ of $G_{\bar F}$ (`borel`, `torus`, `b`, `t'`, `pair`)
  together with automorphisms $e$ of the Borel subgroup and $d$ of the torus such
  that $b \circ e = \mathrm{Ad}(p\alpha) \circ b$ and
  $t' \circ d = \mathrm{Ad}(p\alpha) \circ t'$ (`preservesBorel`, `preservesTorus`);
- the equality of images of $t_{\bar F}$ and $t'$ (`range_eq`);
- the inclusion of the fixed subgroup of $\mathrm{Ad}(p\alpha)$ on $G_{\bar F}$
  (the full geometric centralizer of $p\alpha$) in the image of $t'$ (`fixed_le`).

`exists_preservedEnclosingTorus` proves that such data exist when $G$ is connected
reductive and $p$ has a `RegularModel` (the full centralizer of $p\alpha$ is a
commutative closed subgroup whose identity component is a torus, and $p\alpha$
preserves a Borel pair geometrically), assuming
[`InvariantBorelExistenceStatement`](InvariantBorelExistence.md).
This hypothesis is a cocharacter version of the first step of Labesse II.1.1.
It gives an invariant regular cocharacter (`InvariantBorelDirection`) for every
automorphism of a connected reductive group over an algebraically closed field
preserving a Borel pair. Its parabolic is the Borel subgroup and its centralizer
is the torus.

It is the analogue of `exists_enclosingTorus` (module
[`CentralizerTorus`](CentralizerTorus.md)) without the hypothesis that $\alpha$ has
finite geometric outer order. That hypothesis serves there only to produce the
invariant cocharacter.

## Proof

The fixed subgroup of $\mathrm{Ad}(p\alpha)$ is closed
(`endomorphismFixedSubgroup_isClosedRepresentable`), so the model's inclusion
$i : Z \to G$ is a closed subgroup. The identity component $Z^\circ$ is a torus and
extends to a maximal $F$-torus $t : T \to G$ through a morphism
$f : Z^\circ \to T$ (`exists_maximalTorus_extension_of_finiteType`).

Over $\bar F$, take the preserved Borel pair $(b, t')$ of the model and apply the
assumed statement to $\mathrm{Ad}(p\alpha)$. This gives a cocharacter $\lambda$ fixed
by $\mathrm{Ad}(p\alpha)$ whose centralizer is represented by $t'$.

- The geometric fixed subgroup is represented by $i_{\bar F}$ and is commutative,
  so it lies in the image of $t'$ (`InvariantBorelDirection.fixed_le_torus`).
  This gives `fixed_le`.
- Since $\lambda$ is fixed, it factors through $i_{\bar F}$. As $\mathbb G_m$ is
  connected, it factors through the identity component of $Z_{\bar F}$, which is
  the base change of $Z^\circ$ (`IdentityComponent.baseChangeIso`), and hence
  through $t_{\bar F}$ via $f$.
- $t_{\bar F}$ is a maximal torus (`isMaximalTorus_baseChange_of_torusCentralizer_eq`
  with `maximalTorusCentralizer`), and it centralizes $\lambda$, which factors
  through it. Thus it lies in the centralizer of $\lambda$, the image of $t'$. The
  resulting morphism $r$ with $t' \circ r = t_{\bar F}$ is an isomorphism by
  maximality of $t_{\bar F}$, which gives `range_eq`.
