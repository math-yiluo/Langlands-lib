# The commutator pairing of a group whose commutators are central

This module sets up the commutator pairing that Kaplan, Lapid and Zou
use for groups of Heisenberg type, in the generality of an arbitrary
group whose commutators are central. It proves that the quotient by the
centre is commutative and that the commutator descends to a
bimultiplicative, alternating and nondegenerate pairing on that
quotient.

## Setting

\(N\) is a group. `CommutatorsCentral N` states that every commutator
\([x,y]=xyx^{-1}y^{-1}\) lies in the centre \(Z(N)\). The centre is
given its commutative group structure `centerCommGroup`.

## Results

Assume `CommutatorsCentral N`.

- `commutatorElement_mul_left_of_central` and
  `commutatorElement_mul_right_of_central`: \([xy,z]=[x,z][y,z]\) and
  \([x,yz]=[x,y][x,z]\). They follow from Mathlib's
  `commutatorElement_mul_left_eq_conj_mul` and
  `commutatorElement_mul_right_eq_mul_conj`, since conjugation fixes the
  central commutators.
- `commutatorElement_eq_one_of_mem_center_left` and `_right`: the
  commutator with a central element is trivial.
- `commutatorRight x` is \(y\mapsto[x,y]\) as a homomorphism
  \(N\to Z(N)\).
- `commutatorPairing` is the induced homomorphism
  \(N/Z(N)\to\operatorname{Hom}(N/Z(N),Z(N))\), with
  \(\langle xZ(N),yZ(N)\rangle=[x,y]\) (`coe_commutatorPairing_mk`). It
  descends in both variables because commutators with central elements
  are trivial.
- `commutatorPairing_self`: the pairing is alternating.
  `commutatorPairing_swap`: it is skew-symmetric,
  \(\langle q,r\rangle=\langle r,q\rangle^{-1}\).
- `eq_one_of_commutatorPairing_eq_one` and
  `commutatorPairing_injective`: the pairing is nondegenerate. If
  \([x,y]=1\) for every \(y\), then \(x\) is central.
- `quotient_center_mul_comm`: \(N/Z(N)\) is commutative, because
  \((xy)^{-1}(yx)=[y^{-1},x^{-1}]\) is central.
- `commutatorPairing_mem`: if every commutator lies in a subgroup
  \(A\), every value of the pairing lies in \(A\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659),
§3.2, printed p. 1048 (PDF p. 8). For an \(\ell\)-group \(N\) and a
finite cyclic subgroup \(A\) of \(Z(N)\), the pair \((N,A)\) is of
Heisenberg type if \([N,N]\subset A\) and \(X=N/Z(N)\) is finite.
Lemma 3.6 states: (1) \(X\) is abelian; (2) the commutator induces a
bimultiplicative, alternate and non-degenerate pairing
\(X\times X\to A\), hence an isomorphism
\(\iota\colon X\to\operatorname{Hom}(X,A)\), which identifies \(X\) with
its Pontryagin dual. The proof on printed p. 1049 (PDF p. 9) calls it
elementary and argues the surjectivity of \(\iota\) from finiteness.

The module proves (1) and the pairing statements of (2), including
the injectivity of \(\iota\), for any group whose commutators are
central, with values in the centre. Values in \(A\) follow from
`commutatorPairing_mem`. The proofs are derived. The module does not
use the finiteness of \(X\) or the cyclicity of \(A\). It does not prove
the surjectivity of \(\iota\), the identification with the Pontryagin
dual, or parts (3)–(6) of the lemma.
