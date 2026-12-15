# Counting induced packet occurrences

The three statements in `Langlands.Endoscopy.Packet.Induction` isolate the
finite sums in AGIKMS Lemma 1.10.2. The module states them and checks their
applications conditionally. The packet description, the decomposition of
induced traces and the endoscopic character relations are inputs to the
mathematical application. The finite statements require no analytic model
for the test functions or the representations.

## From an inducing class to all its copies

Take `L : PairedPacket M A` and `P : PairedPacket G B` as in
[Pairing](Pairing.md). Here `M` and `G` stand for **types of irreducible
classes** of the Levi and ambient group. They may be infinite. For either
packet `P.Support` is the finite range of its label map, and `P.toSupport`
restricts the codomain to this range. No passage to outer orbits is implicit.

In `D : InductionData L P`, write $R_x$ for `D.Summand x` and $q_x$ for
`D.label x`. These are a finite index type of summands of the induction of
$x$ and their target classes. Data on unused Levi classes can be empty.
Write $a$ and $p$ for the two packet label maps. The induced occurrences
`D.Occ` and the supplied equivalence `D.matchOcc` have the form
\[
 J=\coprod_{i\in L.\mathrm{Occ}} R_{a(i)}
 \xrightarrow{\ \sim\ } P.\mathrm{Occ},\qquad
 p(\mathrm{matchOcc}(i,r))=q_{a(i)}(r).
\]
The equality is `D.preserves`. In particular `D.constituent` takes $(i,r)$
to $q_{a(i)}(r)$ in `P.Support`. The equivalence only matches labels. It
imposes no condition on either pairing.

`D.Induces x s` means that $x$ occurs in $L$ and $s$ lies in the image of
$q_x$. `D.MultiplicityFree` requires injectivity of each such $q_x$ for
occurring $x$, and `D.Disjoint` requires disjoint images for distinct
occurring $x$. `CountingStatement` gives four conclusions under these two
hypotheses.

1. Each $s$ in `P.Support` has exactly one inducing class $x$.
2. Whenever `D.Induces x s`, `P.multiplicity s = L.multiplicity x`.
3. The fibres of `P.toSupport` and `D.constituent` over each $s$ have the
   same `Nat.card`, in the form used by `ScalarComparisonStatement`.
4. Given $c_x:R_x\to\mathbb C$, the weight `D.weight c` at $(i,r)$ is
   $c_{a(i)}(r)$. It equals `D.scalar c` composed with `D.constituent`.
   The definition of the scalar chooses a target occurrence over $s$ and
   transports it back by `D.matchOcc.symm` to evaluate the weight.

Indeed, matching gives existence and the third conclusion. Disjointness
fixes the class $x$ and injectivity fixes the single $r$ over $s$ within
that class. Thus each occurrence of $x$ contributes once, with the same
weight. The input $c_x(r)$ already uses **one value for all copies** of
this marked summand. This expresses the dependence on the two isomorphism
classes in the proof on p. 32, since $r$ is determined by $x$ and $q_x(r)$
for occurring $x$. If the operator scalars are initially indexed by Levi
occurrence as well, agreement across copies must be supplied to use this
input. The finite argument imposes no analogous agreement on the pairings.

## Character sums and scalar comparison

Let $S=\mathrm{Supp}(P)$, $I=P.\mathrm{Occ}$ and $q=\mathrm{constituent}$.
Take $d\in\mathbb C$ and any family of functions $\Theta_s$ from `Test`
to $\mathbb C$. Both identities use `ScalarComparison.expansion` and hold
as statements about functions of the test. `PairedExpansionStatement` asks
for the following equality for every $u\in B$, with $e_i= P.\mathrm{pairing}(i)(u)$.
\[
 d\sum_{i\in I}e_i\Theta_{p(i)}=
 d\sum_{s\in S}\left(\sum_{i\in P.\mathrm{Fiber}(s)}e_i\right)\Theta_s .
\]
The inner sum is `P.fiberSum`. This identity needs no induction data.
`ScalarExpansionStatement` assumes `D.MultiplicityFree` and `D.Disjoint`
and asks for
\[
 d\sum_{j\in J}\mathrm{weight}(c,j)\Theta_{q(j)}=
 d\sum_{s\in S} m_P(s)\,\mathrm{scalar}(c,s)\Theta_s .
\]
Here $m_P(s)$ is the natural number `P.multiplicity s` cast to $\mathbb C$.
Grouping the left side over $s$ first gives one term per Levi occurrence
of the unique $x$ inducing $s$, so the multiplier is $m_L(x)=m_P(s)$.

For the source take $d=[G:G^\circ]^{-1}$ and evaluate the complete
normalized operator, including the Levi extension factor, on each summand.
In (ECR2) the argument $s_\psi s_u$ of (A-LIR) leaves the pairing evaluated
at $s_u$ because $s_\psi^2=1$. This is the element denoted by `u` in the
finite formulas. One can use `GoodFamily.onOccurrences` to evaluate a
quotient pairing on the coordinate group from [Occurrence](Occurrence.md).

The generic `example` applies
[`ScalarComparison.scalarComparison`](../ScalarComparisonProof.md) assuming
`CountingStatement` and its two induction hypotheses. Its class type is
`P.Support`, with indices $I,J$ and maps `P.toSupport`, `D.constituent`.
It uses conclusions 3 and 4 and requires in addition $d\ne0$, linear
independence of $\Theta$ over $\mathbb C$, signs $e_i\in\{1,-1\}$ for
every $i$, and unit norm of `D.weight c j` for every $j$. The last condition
applies in particular at the representatives defining `D.scalar`. Under
these conditions equality of the two occurrence expansions is equivalent to
$e_i=\mathrm{scalar}(c,p(i))$ for every $i$. The sign and norm properties
are external to the reindexing identities. The root-of-unity argument is
outside this module.

## Two copies and two summands

`Induction.Examples.twoCopies` takes two Boolean Levi occurrences labelled
by `()`. Each induction has summand labels `false` and `true`. The target
occurrences are the four pairs $(i,r)$ with label $r$, matched by the
identity. Lean checks both induction hypotheses and the failure of Levi
multiplicity one. For each $r$ the first copy has trivial pairing, the
second the nontrivial sign of `A Unit`. Evaluating at `e ()` gives $+1$
and $-1$ and witnesses failure of `target.ConstantOnFibers`.

The examples apply the statements as hypotheses. Counting gives multiplicity
two for each Boolean label. Reindexing its fibre by the first coordinate
makes the paired coefficient vanish, so the paired expansion is zero.
For arbitrary `c : Bool → ℂ` the scalar expansion instead specializes to
$d\sum_{s\in S}2c(s)\Theta_s$. These are finite test data, with no claim
that they realize a packet of a classical group.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf` in `agikms-2410-13504-v3`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §1.6, pp. 21–22 (multiset, sign pairing and (ECR2)), and §1.10,
pp. 30–32 (normalized operator, (A-LIR), (LIR), Lemma 1.10.2 and its proof).
The dependent sum, support restriction and representative choice encode the
finite indexing steps of that proof.
