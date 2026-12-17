# Detecting the action of the pinned reflection

`Langlands.Endoscopy.Outer.TwistedGenericStatement` is a sufficient
criterion for `Tempered.DetectsOuterGeneric`. Its first conclusion also
applies to a finite family unrelated to the packet. The normalization
comes from comparison of orbital integrals at the split torus and the
regular terms of three local character expansions. No value of the
pairing of a source packet member with an outer element is prescribed.

## Local data

Let $F$ be a nonarchimedean local field of characteristic zero with
normalized absolute value. Choose a nontrivial continuous additive
character $\psi$ and $\varpi\in F^\times$ with $|\varpi|<1$. Write
$n=p+q$. In a packet table `B` take a presented tempered parameter `x`
and a component vector `s` outside `family.plus`. `EvenIndex` specifies
the even orthogonal index of rank $n+1$ and discriminant class $d$.
It identifies the Weil group topologically with the local Weil group
of $F$ and requires the kernel of the index character to be the stabilizer
of a square root of $d$. An absent character denotes the trivial character.

For the chosen endoscopic data `D.E x s` the positive and negative
indices must be $\mathrm{Sp}_{2p}$ and $\mathrm{Sp}_{2q}$.
`OddFactorsStatement` gives the symplectic kinds and vanishing of all
three Arthur elements from the presented tempered source and the
component condition. `Realization` identifies the source and the
two targets with the corresponding matrix groups as in `OrbitalModel`.
It identifies the source identity component with the special orthogonal
group. The source is the full quasi-split orthogonal group of dimension
$2n+2$. Transport the reflection $\epsilon$, the unipotent radical $U$
and the simple-root character $\chi$ of `EvenWhittakerStatement` through
the source isomorphism. The targets use the `SplitBC` unipotents and
characters with the same $\psi$.

`RealizesMatching` equates the matching relation for the **chosen**
embedding with `OrbitalData.Matches` on every supported source test
and every pair of target tests. The latter compares normalized twisted
orbital sums to products of stable sums on all regular norm fibers.
This hypothesis identifies a relation and supplies no witnesses. For
Whittaker-normalized transfer the factors of `OrbitalData` must be
instantiated with those of that transfer. Neither the embedding nor
its factors are constructed by this criterion.

## Analytic hypotheses

Use `Geometric`, `SplitComparison`, `LieTransfer` and `LocalLifts` of
`LocalTestStatement` with the indicated realizations and orbital data.
In particular these include comparison at the split ray, transfer to
finite sums of tensors on the Lie algebras, the stable limits on all
regular rays, Fourier compatibility and the descent formulas. They
do not require a matched tensor with specified traces.

`CompactApproximation` assumes a common sequence of compact character
projectors and compatible Lie tests as in `RodierCoefficientStatement`.
Assume open kernels for $\chi$ and the compact characters, and a
`RodierFiltration`. The conjugated compact subgroups factor into growing
parts of $U$ and shrinking opposite subgroups, with character separation
for the new elements at each step. For every tempered irreducible source
representation $\pi$ whose Whittaker space is zero or a line, assume a
local character expansion with unspecified coefficients. Smoothness and
finite Whittaker dimension allow `RodierRestrictionStatement` to give
stabilization of the restriction to the dual of the compact eigenspace.
Require the source Haar measure to be
right invariant as well as left invariant. The compact approximation
argument then gives the distinguished regular coefficient
$$
 |2|^{-n}\operatorname{tr}\bigl(
 \ell\mapsto\ell\circ\pi(\epsilon)
 \mid\operatorname{Hom}_U(\pi,\chi)\bigr).
$$
The factor $|2|^{-n}$ is also the source Jacobian multiplying the full
group trace in `Chart.Expands`. It is retained in residue characteristic
two. The action is defined using preservation of $(U,\chi)$.
`OrdinaryCoefficients` requires the analogous expansions for the two
target packets, with regular coefficients the indicators of nonzero
Whittaker space. Each indicator must have exactly one contributing
occurrence. Vanishing on nongeneric target representations is
part of these hypotheses. A formula for the modulus of a transfer
constant would still leave its phase undetermined.

## Conclusions and argument

Given any finite family of tempered irreducibles with these Whittaker
dimensions, there is a single test $f$ supported on the negative
component and one matching pair of target tests with endoscopic
value one. For each family member the full trace $t=\Theta_\pi(f)$
vanishes if the Whittaker space is zero and satisfies
$\ell\circ\pi(\epsilon)=t\ell$ for every Whittaker functional $\ell$.
Thus it gives the actual eigenvalue when the space is a line.

Indeed, transport preservation from `EvenWhittakerStatement` and use
$\epsilon^2=1$. Assemble the individual expansions obtained from
`RodierCoefficientStatement` into the indexed source expansion by
evaluating each singleton expansion at its sole index. Apply
`LocalTestStatement` to the family and the two lists of
target packet occurrences. Its source test vanishes on the identity
component, as `Support` requires for `s`. Both target tests are connected
tests since every target point belongs to the identity component.
`RealizesMatching` converts the orbital equality for this triple into
matching for the chosen embedding. The Lie algebra tensor sum has
already been reduced to a single tensor before the group comparison.

The target group indices $[H:H^\circ]$ are both one. With zero Arthur
elements the two connected values therefore sum the ordinary character
values over occurrences, giving one on each side by uniqueness.
`PacketDetectionStatement` implements this calculation and converts
the source traces to `ActsBy`.

The determinant of $\epsilon$ is $-1$. By `CosetTraceStatement`, the
source test is the left translate by $\epsilon$ of the zero extension
of a test $\phi$ on $G^\circ$. The full trace equals
`cosetTrace` on $\phi$ with the restricted Haar measure. For the source
packet the statement also records the distribution identity
$$
 \Theta_{x,s}(f)=\tfrac12\sum_j
 \operatorname{sign}_B(x,j,s)\,
 \operatorname{cosetTrace}(\epsilon,\pi_j,\phi).
$$
Here $j$ runs over all occurrences and $\operatorname{sign}_B$ denotes
the pairing evaluated at the given representative, with no assumption
on its value. The factor $[G:G^\circ]^{-1}=1/2$ enters only in the
packet distribution. This calculation does not require an endoscopic
character relation.

Finally assume that all source packet members are tempered and that two
distinct occurrences have one-dimensional Whittaker spaces, with zero
spaces at all other occurrences. The packet itself is then an eligible
family covering all its labels. The single matching triple with coefficient
one gives `DetectsOuterGeneric`. This specialization only needs the
dimensions of these spaces. It does not identify which occurrences are
the extensions of a connected representation.

## Sources and scope

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
  relations and co-tempered A-packets of classical groups*,
  arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  p. 17, (ECR2) pp. 22–23, Remark 2.1.2 p. 34 and §A.3 pp. 140–142
  for the reflection, test conventions and Whittaker data. Remark D.2.2
  p. 182 treats connected tests and explains the index in the stable
  distribution.
* S. Varma, *On descent and the generic packet conjecture*, Forum Math.
  29 (2017), `varma-descent-generic-packet-2017-pdf`, SHA-256
  `e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`,
  (4.4) and Notation 4.14 p. 129, Lemmas 5.28–5.29 pp. 141–143,
  Theorem 5.30 and Remark 5.33
  pp. 143–144 for the model of the regular coefficient and measure
  conventions. The criterion leaves the local analytic hypotheses
  explicit, including their validity for the specified groups and measures.
