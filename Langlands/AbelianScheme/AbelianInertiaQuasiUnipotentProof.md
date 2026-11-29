# Grothendieck's monodromy theorem on the rational Tate module

`Langlands.AbelianScheme.abelianInertiaQuasiUnipotent` proves
`Langlands.AbelianScheme.AbelianInertiaQuasiUnipotentStatement`. For an
abelian variety over the fraction field of a strictly Henselian discrete
valuation ring and a prime \(\ell\) invertible on the trait, every element
of the pointed finite étale fundamental group has a positive power whose
action on the rational \(\ell\)-adic Tate module is unipotent. The theorem
uses the actual monodromy representation at the given algebraically closed
geometric point.

## Lean proof

`abelianInertiaQuasiUnipotent_of_arithmetic` applies arithmetic regular
local approximation, strictly Henselian Kummer factorization, and tame
conjugation along a regular local divisor. The proof supplies the Library
proofs of all three propositions to that implication.

The split-trait reduction passes to a finite separable extension that
makes prime torsion rational. A positive power \(g^a\) of the original
loop lifts to the generic fundamental group of the new trait. The
arithmetic approximation then gives one chart carrying the abelian
model and sections that exhaust its prime torsion fibre. At every
\(\ell\)-power level a Galois automorphism over the chart's residue field
raises roots of unity to the same exponent \(q>1\). At each level, the
trivial action on prime torsion makes the relevant finite images
\(\ell\)-groups. The chart comes with a comparison trait that preserves
the uniformizer. Kummer factorization and connectedness of the
pulled-back uniformizer cover give a loop on that trait with the same
value as the split loop in the finite monodromy image. Tame conjugation
and equivariance of the pointed torsion comparisons give a
\(\mathbb Z/\ell^n\mathbb Z\)-linear conjugacy between the actions of
\(g^a\) and \(g^{aq}\) at level \(\ell^n\).

Compatible Tate bases identify the reductions of the integral
characteristic polynomials with those of the finite-level actions.
Equality modulo every \(\ell^n\) gives equality over \(\mathbb Z_\ell\)
and then over \(\mathbb Q_\ell\). Raising eigenvalues to \(q\) maps the
finite spectrum of the action of \(g^a\) to itself. Two iterates of this
map, with indices \(i<j\), agree on the spectrum, so each nonzero
eigenvalue has \((q^j-q^i)\)-th power one. Cayley–Hamilton yields
nilpotence of the action of \(g^{a(q^j-q^i)}\) minus the identity over an
algebraic closure, and injectivity of scalar extension gives nilpotence
over \(\mathbb Q_\ell\).

## Sources

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX,
Corollaire 3.7, gives an open subgroup of inertia acting unipotently on
the integral Tate module. Over a strictly Henselian trait the inertia
group is the full generic fundamental group, and every element has a
positive power in the open subgroup. The registered transcription is
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`,
`SGA7-I-Expose-IX-section-3.html`, SHA-256
`a446d3a7a86b63b472924897cfd90eb6b9a4417a51ff6944a81c3c6f2672fcc5`.

The Lean proof uses the arithmetic argument in Deligne, *Résumé des
premiers exposés de A. Grothendieck*, SGA 7 I, Exposé I, §0.4.1, Lemma
0.5.1, Proposition 1.1, and Variantes 1.3 and 1.4 (pp. I-4–I-7),
directly on the finite Tate actions. The registered source is
`deligne-1972-sga7-i-expose-i-monodromie`, SHA-256
`b5a598de1362529cd2be9f71ba17a40e07bc36cef9431f0586caa317653957ce`.
