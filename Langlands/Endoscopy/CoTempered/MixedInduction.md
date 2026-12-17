# Induction with one mixed residual block

`Langlands.Endoscopy.CoTempered.MixedInductionStatement` is a conditional
form of the argument in AGIKMS Lemma 7.6.1. It gives both
`D.MultiplicityFree` and `D.Disjoint` for
[`Packet.InductionData`](../Packet/InductionStatement.md). It also states
the residual classification and says that each induced summand is
non-tempered exactly when the inducing residual class is non-tempered.
This module defines the inputs and states the implication.

## Parameters and classes

In the source $F$ is nonarchimedean of characteristic zero, $E=F$ or a
quadratic field extension, and $G$ is quasi-split odd special orthogonal,
symplectic, full even orthogonal or unitary. Fix a parabolic with Levi
$\mathrm{GL}_d(E)\times G_0$. Fix the discrete series $\pi_{\rm GL}$ of
parameter $\phi_{\rm GL}=\rho_{\rm GL}\boxtimes S_{2\alpha+1}$. Write

$$
 \psi_0=\phi_0\oplus \rho_1\boxtimes S_{2x}\boxtimes S_2,
 \qquad \Delta=\Delta([1-x,x]_{\rho_1}).
$$

Here $\phi_0$ is tempered and $\rho_1$ irreducible and conjugate-self-dual.
Use normalized induction. The segment has length $2x$ and center $1/2$.

`MixedBlocks` uses a type `W` of Weil class labels, with `dual` interpreted
as conjugate dual. `TemperedBlockMultiset W` is the multiset of pairs of such a label and
a positive Deligne dimension. `gl` is the single discrete block, `base`
is $\phi_0$, `rho` is fixed by `dual`, and `n` is $2x-1$.
`residual` appends the mixed block to the Arthur-trivial inflation of
`base`, listing Deligne before Arthur. `extend` adds the GL block and its
conjugate dual to the two sides of a multiset. `diagonal` adds the blocks
of dimensions $2x+1$ and $2x-1$ on $\rho_1$ to `base`, omitting the latter
at $x=1/2$. `correctionElement` uses the sum of the two corresponding
component generators, just $e(\rho_1,2,1)$ in the boundary case.

The implication works for arbitrary groups with topologies and arbitrary
block labels. Group and complex representation carrier universes are
independent at each of the two ranks. Both packet label types are genuine
`SmoothRep.IrreducibleIsoClass` types. Apply the result with `L` the packet
of `residual`, identifying its labels $z$ with Levi labels
$\pi_{\rm GL}\boxtimes z$ since the GL factor is fixed. `D.label z` lists
the irreducible summands of $I_P(\pi_{\rm GL}\boxtimes z)$ with repetitions.
`P` may simply record the resulting occurrences. The equivalence in `D`
counts every occurrence of a given $z$ separately. Neither injectivity of
`L.label` nor any character identity for `P` is needed. No passage from
full orthogonal classes to special orthogonal classes or outer orbits is made.

## Inputs in `MixedInputs`

`param₀` and `param` are the tempered parameter assignments at the residual
and ambient ranks, returning `none` on non-tempered representations. In the
application the labels at the two intermediate ranks are supplied as
`SigmaClass` (the finite set of classes $\sigma\in\Pi_{\phi_0}$) and
`TempClass` (the tempered classes needed after inducing with $\pi_{\rm GL}$).

* A `StandardModule` consists of a finite-length smooth complex
  representation and a chosen simple head in the sense of
  [`IsIrreducibleHead`](../../Representation/Classification/ConstituentRelations.md).
  All surjections to irreducibles have the same kernel. This includes the
  required head multiplicity one. The class `label` is the class of this
  quotient, while `factors` is the full integral sum of
  [composition factors](../../Representation/Smooth/IrreducibleCompositionFactors.md).
* `standard σ` represents $\Delta\rtimes\sigma$. `transfer` takes the
  transferred Grothendieck equality in irreducible coordinates, with
  $U_\sigma$ these modules and $C$ the diagonal packet `correction`.

  $$
  \sum_\sigma [U_\sigma]
    =\sum_{j\in L.\mathrm{Occ}}[L_j]
       +\sum_{j\in C.\mathrm{Occ}}\epsilon_j [C_j].
  $$

  This uses the indexing of the standards for $\phi_{\psi_0}$ by
  $\Pi_{\phi_0}$. `pairing` identifies the integer coefficients with
  the complex pairing at `correctionElement generator`. `diagonal` assigns
  each correction label the tempered diagonal parameter. `other` requires
  temperedness of every constituent of $U_\sigma$ other than its quotient
  class. It is the consequence of the Casselman criterion used on p. 134.
* `TemperedBounds` records a multiset of ambient tempered packet labels at
  the extended parameter. It has no duplicates and contains the multiset
  of an individual induction and the sum of the multisets of two distinct
  inductions from the same parameter. The inclusions count multiplicities.
  `tempered` imposes these conditions only for $z$ in `L.Support` with
  `param₀ z = some φ`. `extendsParam` assigns each such summand the
  parameter $\phi_{\rm GL}\oplus\phi\oplus{}^c\phi_{\rm GL}^\vee$.
  `smaller` supplies the same bounds for the lists `inner σ` of constituents
  $\pi_i$ of $\pi_{\rm GL}\rtimes\sigma$, all with input parameter `base`.
* `outer σ i` represents $\Delta\rtimes\pi_i$. `positive` says its
  Langlands quotient is non-tempered. `uniqueness` recovers the class of
  $\pi_i$ from the quotient class, the needed part of uniqueness of
  Langlands data with $\Delta$ fixed.
* For each non-tempered $z=\operatorname{head}(U_\sigma)$ occurring in `L`,
  `quotient` gives the map
  $$
  \bigoplus_i (\Delta\rtimes\pi_i)\twoheadrightarrow
     \bigoplus_{r\in D.\mathrm{Summand}(z)} V_r,
     \qquad [V_r]=D.\mathrm{label}(z,r).
  $$
  `SemisimpleQuotient` expresses this by a matrix of actual intertwiners
  and joint surjectivity for arbitrary target vectors. Repeated targets
  are allowed. In the source this uses induction of the residual quotient,
  transitivity, commutation of $\pi_{\rm GL}$ with $\Delta$, the smaller
  tempered decomposition, additivity and semisimplicity of the resulting
  induction. The map and decomposition are inputs, including the
  identification of the full induction with this direct sum.

## Scope and source

Hypothesis 6.1.1 gives packets with (ECR1), (ECR2) and (A-LIR) at tempered
parameters of $G$ and all A-parameters of every classical group of smaller
standard dimension. In particular the residual packet theory is in range.
As in [the classification induction](../Classification/Induction.md), the
stronger tempered properties are separate data. This implication does not
derive the transferred equality from a GL exact sequence or prove the
packet inclusions, tempered multiplicities, parameter assignments, criterion
for other constituents, classification of standard modules, or induction
and semisimplicity inputs. Realizing these data for the indicated groups,
parameters and normalized functors remains necessary. It requires no general
multiplicity theorem, later unitarity theorem, or general endoscopic
character relations at ambient rank.

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See Lemma 7.6.1 and proof, pp. 133–135, Hypothesis 6.1.1 and Remark 6.1.2,
pp. 103–104, and Lemma 1.10.2 and Remark 1.10.3, pp. 31–32. The multiset
bounds and the surjective matrix express the two direct sum arguments on
pp. 134–135 in a form independent of the realization of normalized induction.
