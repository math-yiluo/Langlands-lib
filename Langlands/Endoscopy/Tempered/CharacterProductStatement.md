# Auxiliary characters, tensor tests and Whittaker data on direct products

`Langlands.Endoscopy.Tempered.DirectProduct.CharacterProductStatement` states
how the character laws for twisted transfer pass to a finite product. Each
index can stand for a whole cycle. The twist acts **within** each factor.
This is a consequence of the individual laws, derived here for the product
calculation in AGIKMS §1.10 and Lemma 6.3.1. The file states the result.

## Lifts and transfer factors

Write $G_i$ for the source group with twist $\theta_i$ and
$\pi_i:J_i\to H_i$ for the projection of the auxiliary extension. In the
application these are homomorphisms of rational point groups, with $J_i$
the group denoted by $H_1(F)$ in KS. See also the rational point map
[`Auxiliary.project`](../SimultaneousTransfer/Auxiliary.md). For the group
calculation any homomorphisms suffice. In particular, the assertion compares
existing lifts, so it needs no surjectivity hypothesis.

`kernelCoordinates` identifies the kernel of $\pi=\prod_i\pi_i$ with the
product of the kernels. For characters $\kappa_i$ on these kernels,
`auxiliaryProduct` evaluates $\kappa(z)=\prod_i\kappa_i(z_i)$ under this
identification. A character on $\ker\pi$ equals $\kappa$ if and only if it
restricts to $\kappa_i$ on every coordinate subgroup. This determines the
character even when no matching pairs exist. Continuity of all $\kappa_i$
implies continuity of $\kappa$ for the subgroup and product topologies.

For a KS $z$-pair take $\kappa_i=\lambda_{H_1}$ in the classical Langlands
pairing of KS2 §5.4. Its parameter is the composite from the Weil group to
${}^L Z_1$ in KS §2.2. For the product of the $z$-pairs the restrictions
come from projection of this parameter onto the individual dual tori by
naturality of that pairing. The Lean statement gives the restriction
criterion on characters. The identification of parameters and the
Langlands pairing with its naturality are external inputs if the character
is supplied via the dual description.

`TransferLaw` uses the convention

$$
 \Delta_i(z_i y_i,x_i^{-1}\delta_i\theta_i(x_i))=
 \kappa_i(z_i)^{-1}\omega_i(x_i)\Delta_i(y_i,\delta_i).
$$

The character $\omega_i$ is the source character. KS2 §5.4 keeps KS
Lemma 5.1.C and Theorem 5.1.D(2) with the classical characters for
$\Delta'$. The Whittaker scalar in (5.5.2) is independent of the pair.
AGIKMS §F.7 calls this Whittaker normalization $\Delta_A$. The combined
law also has the form in MW I.2.1 with the discriminant term removed. The
character calculation by itself makes no comparison of discriminants or
absolute normalizations.

Supply functions $\Delta_i$ on all pairs satisfying the individual law.
Use zero off the matching locus, including outside the regular domain when
extending to the entire group. This uses invariance of that locus under
kernel translations and rational twisted conjugacy. `factorProduct` is the
pointwise product of these functions. It satisfies `TransferLaw` for
$\pi$, $\kappa$, [`piTwist`](../../TraceFormula/PiTwistedOrbitalProduct.md)
and `externalCharacter` of the $\omega_i$. When all $\omega_i=1$, changing
$y$ to any other lift $y'$ of the same tuple and simultaneously conjugating
$\delta$ multiplies the value by $\kappa(y'y^{-1})^{-1}$. The element
$y'y^{-1}$ is `liftDifference`. No cancellation of a transfer factor is
needed, so the law includes zeros. Identifying this function with the
independently normalized factor of the product is a separate calculation.

## Test functions

`AuxiliaryTest` requires local constancy, a compact set downstairs containing
the projection of the nonzero locus, and $f(zy)=\kappa(z)^{-1}f(y)$. For
locally constant functions the nonzero locus is closed. With the quotient
topology downstairs these are the compact support modulo kernel and character
conditions of MW I.2.4 in the nonarchimedean case. The tensor
$y\mapsto\prod_i f_i(y_i)$ again has these properties. Its projected
support is contained in the product of the compact sets. With compactly
supported individual tests the tensor formula is the evaluation of
[`SchwartzBruhat.piTensor`](../../HarmonicAnalysis/SchwartzBruhatPiTensor.md).

## Product pinning

For subgroups $U_i\le G_i$ with characters $\chi_i$, `whittakerCharacter`
is the product of their pullbacks along `subgroupCoordinate`. If each
$\theta_i$ preserves its pair in the sense of
[`PreservesCharacter`](GLCycleWhittakerStatement.md), the product twist
preserves the product pair. In particular
[`glCycleWhittaker`](GLCycleWhittakerProof.md) supplies that premise for
the indicated GL shifts. For a common additive character $\psi$ and
homomorphisms $s_i:U_i\to (F,+)$ giving the characters as $\psi\circ s_i$,
the product character is $\psi(\sum_i s_i(u_i))$. For KS §5.3 take $U_i$
to be the unipotent radical and $s_i$ the sum of the simple-root coordinates
from the chosen splitting. In the product splitting those coordinates are
the disjoint union of the individual coordinates. The statement assumes the
individual presentations and stability. It does not construct splittings or
assert genericity for arbitrary subgroup characters.

## Sources

* KS, Kottwitz and Shelstad, *Foundations of twisted endoscopy*,
  `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, PDF SHA-256
  `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`,
  §2.2 pp. 23–24, (5.1.1) p. 51, Lemma 5.1.C p. 52, Theorem 5.1.D(2)
  p. 55 and §5.3 pp. 61–62.
* KS2, Kottwitz and Shelstad, *On splitting invariants and sign conventions
  in endoscopic transfer*, `kottwitz-shelstad-1201-5658-v1-pdf`, PDF SHA-256
  `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`,
  §§5.3–5.4 p. 14 and §5.5 (5.5.2) p. 15.
* MW, Mœglin and Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF
  SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
  I.2.1 p. 28 and I.2.4 p. 34.
* AGIKMS, Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
  relations and co-tempered A-packets of classical groups*,
  `agikms-2410-13504-v3-pdf`, PDF SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.2 p. 17, §1.10 p. 30, Lemma 6.3.1 pp. 106–107 and §F.7 p. 212.
