# Regrouping the regular κ-expansion along endoscopic classes

`GaloisTransfer.regularStabilizationReduction` proves
[RegularStabilizationReductionStatement](RegularStabilizationReduction.md).
Its five hypotheses imply
[RegularStabilizationStatement](RegularStabilization.md) by the passage from
(9.6.5) to (9.6.6) in Kottwitz, *Stable trace formula: elliptic singular terms*,
Math. Ann. 275 (1986), pp. 395–396, with Lemma 9.7, pp. 396–397. The proof uses
`GaloisTransfer.regularTransfer`, which proves `GaloisTransfer.RegularTransferStatement`
(§6.10(b)), and `strongRepresentativeTransport`, which proves
`StrongRepresentativeTransportStatement`. It also uses `strongRepresentativeDescent`,
which proves `StrongRepresentativeDescentStatement`.

## Setting up

Fix $G$, the setting $S$ with quasi-split inner form $J$, a dual model $M$, a section
$E$ of elliptic triples, measures $m$, an adelic test function $f$ and endoscopic tests
$t$ satisfying `TripleSection.Matches`. The second component of
`RegularInnerFormStatement` makes the derived subgroup of every `Choice` of $J$ simply
connected. Together with `RegularSetting.quasi`, this is the hypothesis of the
transfer, existence and correspondence statements. `RegularExpansionStatement`, applied
to the two duality hypotheses and to the continuity and compact support of $f$, gives
two facts. The terms `RegularSetting.weighted` have finite support on dependent pairs
$(p,a)$. The regular term is
$$m.\mathrm{regularTerm}(f)=\tau_1(G)\sum_p \kappa\text{-}\mathrm{Orb}_p(f),$$
with $\tau_1(G)$ written `groupTau S.a`. Here $\kappa\text{-}\mathrm{Orb}_p$ is
`RegularSetting.kappaOrbital`, the sum of the weighted terms over $a$. By the first
fact and the private lemma `sumSupport`, it has finite support in $p$.

## Transport to the representative of the section

The private lemma `transportClass` takes an equivalence of triples $A\sim B$ and a
class $z$ of `EndoscopicClasses M A`. It returns a class $w$ of
`EndoscopicClasses M B` and an isomorphism $e$ with `CarriesClass M A B z w e`.

1. The equivalence gives an isomorphism $e:H_A\simeq H_B$, a matrix $x$ and, for the
   torus of the representative of $z$, a torus $b$ of $H_B$ with an isomorphism $j$.
   The square with the inclusions commutes, and a matrix $y$ in the dual group of $B$
   intertwines the dual embeddings.
2. `StrongRepresentativeTransportStatement` makes $b$ elliptic and the transported
   point a strongly regular representative $r$ of $H_B$. It also identifies the image
   of the point under $e$.
3. The private lemma `pushImage` transports `HasStrongImage`. Let $j$ carry one point
   to the other and intertwine the dual embeddings up to conjugation by
   $d\in\hat G$. Precompose the admissible isomorphism with the base change of
   $j^{-1}$ and multiply its matrix by $d^{-1}$. The private lemma `pointChange`
   (naturality of base change of points) shows that the image in $G$ does not change.
   With $d=yx$ this gives `HasStrongImage M B r`.
4. The chosen representative of the stable class of $r$ may differ from $r$.
   `strongRepresentativeDescent` relates the two representatives by an isomorphism
   of their tori over $F$. It carries one point to the other and becomes conjugation
   by a point over the algebraic closure. The `compare` field of the dual model of $B$ turns this conjugation
   into an element $d$ of the dual group of $B$. A second application of `pushImage`
   with $d^{-1}$ gives strong image for the chosen representative. The resulting class
   $w$ satisfies `CarriesClass` with $e$.

No section of the embedded extension over the Galois group is used.

## Counting the fibre over a pair

Let $p$ be a regular pair of $J$. `EndoscopicPairExistenceStatement` gives a triple
$A$ and a class $z$ with `ComesFrom M A z p`. `TripleSection.unique` gives the
representative $i$ of $A$ in the section, and `transportClass` gives a class $w$ of
$i$ carried from $z$. The first component of `EndoscopicPairCorrespondenceStatement`
at $(A,z)$ has two uses.

- $w$ comes from $p$.
- Any class $u$ of a representative $j$ coming from $p$ is carried from $z$ by an
  isomorphism of triples. Then $j$ is equivalent to $A$, and $j=i$ by uniqueness in
  the section.

At $(i,w)$ the same statement shows that the fibre `PairFibre M i p` is finite, with
cardinality $n=|\mathrm{Out}|$, the order of `ExtensionDatum.Out` of the datum of $i$.
The fibre contains $w$, so $n\neq0$. `RegularCoefficientStatement`, at the coordinates
`E.coeff i` and the torus of the representative of $w$, identifies the
$H$-factor of the coordinates with the positive number $\tau_1(H_i)$, written
`groupTau`. It also identifies `ExtensionDatum.value` with
$\tau_1(G)\tau_1(H_i)^{-1}n^{-1}$. Since `TripleSection.coefficient` is that value,
$$n\cdot\bigl(\iota(G,H_i)\,\tau_1(H_i)\bigr)
 = n\cdot\bigl(\tau_1(G)\tau_1(H_i)^{-1}n^{-1}\,\tau_1(H_i)\bigr)=\tau_1(G)$$
in $\mathbb Q$. The proof casts this to $\mathbb C$.

## Regrouping

The private lemma `regroupPairs` is a statement about finitely supported sums. Let
$C(i,w,p)$ be a relation that assigns to every $(i,w)$ exactly one $p$. Let $v$ be a
finitely supported function of $p$, and let $B(i,w)=v(p)$ whenever $C(i,w,p)$. For
every $p$, suppose that all $(j,w)$ over $p$ have one index $r(p)$, and that the
finite fibre over $p$ at that index satisfies
$|\text{fibre}|\cdot\mathrm{coef}(r(p))\,\mathrm{fac}(r(p))=a$. Then three things hold.
$B$ has finite support on dependent pairs. The function
$i\mapsto \mathrm{fac}(i)\sum_w B(i,w)$ has finite support. And
$$a\sum_p v(p)=\sum_i \mathrm{coef}(i)\Bigl(\mathrm{fac}(i)\sum_w B(i,w)\Bigr).$$
The map $(p,w)\mapsto(r(p),w)$ from the dependent sum of the fibres to the dependent
pairs $(i,w)$ is a bijection. Uniqueness of $p$ gives injectivity, and the index
condition gives surjectivity. The inverse image of the support of $v$ under
$(p,w)\mapsto p$ is finite because each fibre is finite. Its image under the
bijection contains the support of $B$ by matching. Projecting this support to $i$
gives a finite set containing the support of the weighted sums by `sumSupport`.
The private lemma `sigmaSum` writes a finitely supported sum over
a dependent sum as an iterated sum, via `Summable.tsum_sigma`. Summing the constant
value $v(p)$ over each fibre then gives the identity.

The theorem applies `regroupPairs` as follows.

| argument | value |
| --- | --- |
| $C$ | `ComesFrom` |
| uniqueness of $p$ | `GaloisTransfer.regularTransfer` |
| $v$ | the κ-orbital integral |
| $B$ | the stable orbital integrals of the tests $t$ |
| $B(i,w)=v(p)$ | `TripleSection.Matches` |
| $\mathrm{coef}$ | `TripleSection.coefficient` |
| $\mathrm{fac}$ | the $H$-factor of `E.coeff i` |
| $a$ | $\tau_1(G)$ |

With the fibre count above, the two finiteness claims of `regroupPairs` give the first two
conclusions of `RegularStabilizationStatement`, because `TripleSection.stableTerm` is
$\mathrm{fac}(i)\sum_w B(i,w)$. The identity combined with the global formula of the
expansion gives
$$m.\mathrm{regularTerm}(f)=\sum_i \iota(G,H_i)\,ST(f^{H_i}).$$

## Imports

`Langlands.Stabilization.Elliptic.GaloisTransfer.RegularStabilizationReduction`,
`Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferProof`,
`Langlands.Stabilization.Elliptic.StrongRepresentativeTransportProof` and
`Langlands.Stabilization.Elliptic.StrongRepresentativeDescent`.
