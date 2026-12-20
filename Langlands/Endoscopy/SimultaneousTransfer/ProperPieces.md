# Proper detection and lifting from the individual Levis

`Langlands.Endoscopy.SimultaneousTransfer.properPieces` proves
[`ProperPiecesStatement`](LeviInvariants.md): for a
[fixed-measure diagram](../SimultaneousTransfer.md) $D$ with Levi
[layers](Filtration.md) $L$, if every representative $p$ of a proper Levi
carries `LeviData`, then `L.ProperDetection` and `L.ProperLifting` hold.

This is the step of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.4.12, p. 97
(`moeglin-waldspurger-2016-twisted-stabilization-1`), in the proof of
Proposition I.4.11(i). There the cuspidal transfer (3) of I.4.12 is an
isomorphism for each Levi $\widetilde M$ of the chosen set of
representatives. Since transfer is compatible with the actions of
$W(\widetilde M)$, both sides may be replaced by their
$W(\widetilde M)$-invariants. Injectivity of (3) is deduced on p. 98 from
the proof of the elliptic isomorphism (4) of I.4.12, which uses the inverse
transformations of I.4.9, and from cuspidality. Surjectivity is proved on
pp. 98–101: Lemma I.4.9 and a partition of unity on the stable classes of
elliptic semisimple elements reduce it to a local assertion near each such
class. In the Library the two
halves for the smaller diagram are `ellipticDetection` and `cuspidalGluing`
(see [elliptic detection and gluing](Elliptic.md)). The passage to
invariants is `Layers.LeviAction.detect` and `Layers.LeviAction.lift` in
[`LeviInvariants`](LeviInvariants.md).

## Notation

Fix $p$ and `d : L.LeviData p`. It supplies a smaller diagram $M$
(`d.M`) with rows $m$ (`d.m`) and a transfer
$T : M.\mathrm{source}.Q \to M.\mathrm{Elliptic}$ (`d.T`) satisfying
`M.Transfers m T`. It also supplies stable determination of the rows of
every datum, `M.EllipticInversion m`, a parameter space $\Omega$ with its
topology, a labelling `d.label` of the regular indices by `Option Ω`,
`M.LocalComparison m d.label`, and a `LeviAction` relating $M$ to the
coordinates of $D$ at $p$.

## Lemmas on `LeviData`

The proof consists of four lemmas in the namespace
`Langlands.Endoscopy.SimultaneousTransfer.Layers.LeviData`.

* `ker`: for every $x$ in `M.cuspidal`, $T x = 0$ implies $x = 0$. This is
  [`ellipticDetection`](EllipticDetection.md) applied to $M$, $m$, the
  elliptic inversion of `d`, $T$ and its transfer equations.
* `onto`: `M.cuspidalTarget ≤ M.cuspidal.map T`, that is, every stable
  cuspidal family on $M$ fixed by the datum automorphisms is the transfer
  of a cuspidal class. This is [`cuspidalGluing`](CuspidalGluing.md)
  applied to $M$, $m$, the space $\Omega$ with the topology carried by `d`,
  the labelling, the local comparison, stable determination, $T$ and its
  transfer equations. The topology is passed explicitly, since it is a
  field of `LeviData` and not an instance.
* `detect`: if $a$ lies in the invariant cuspidal subspace `L.cusp p` and
  every individual transfer `L.transfer p i _ a` over the fiber of $p$
  vanishes, then $a = 0$. This is `LeviAction.detect` for `d.action` with
  the kernel condition `ker`. There the identification `source` takes $a$
  to a cuspidal class of $M$ fixed by the subgroup $W$. On such a class the
  comparison removes the Weyl translate, so every coordinate of $T$
  vanishes, and `ker` gives the conclusion.
* `lift`: every family $y$ indexed by the fiber of $p$ whose entries lie in
  `L.stableCusp i ⊓ D.fixed i` is the family of individual transfers of
  some $a$ in `L.cusp p`. This is `LeviAction.lift` for `d.action` with
  `ker` and `onto`. There `onto` gives a cuspidal preimage $x$ of the
  expanded family. The equivariance of the action gives $T(gx) = T(x)$ for
  $g \in W$, and `ker` applied to $gx - x$ shows that $x$ is
  $W$-invariant. Hence $x$ corresponds to an element of `L.cusp p`, and
  coverage of the fiber by the top data of $M$ recovers each entry of $y$.

## The theorem

Let $D$ and $L$ be given, together with `LeviData` for every
representative. For `ProperDetection`, take a representative $p$ and
$a \in$ `L.cusp p` with vanishing individual transfers. Choose
`d : L.LeviData p` from the nonemptiness hypothesis and apply `d.detect`.
For `ProperLifting`, take a representative $p$ and a family $y$ as above.
Choose `d` in the same way and apply `d.lift`. The `LeviData` may differ
from one representative to another, and both conclusions hold for every
representative.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
