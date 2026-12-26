# Periodized theta differences and the unitary trace estimate

The sign convention comes from Arthur, *A stable trace formula III*,
§4, proof of Lemma 4.3, p. 57. In the unnumbered identity the correction
is the compact term **minus** the difference of endoscopic and ordinary
compact theta. The reduction on pp. 56–57 uses cuspidality and the
unitary central character to restrict the estimate to matching tempered
forms. The result here is conditional on the orbital identity and the
representation-theoretic inputs to this reduction.

## Ordinary lifts

For a chart with heights in a discrete subgroup \(L\) of a real normed
space, `periodizableClasses` imposes two requirements on a lift.

* There is a representative compact on each coset of the central heights.
* Ordinary height coefficients decrease rapidly for the indicated forms
  with the prescribed central character.

`weighted_mem_periodizableClasses` is a sufficient criterion. The
projection of the orbital support has to be finite under a map injective
on each coset. This gives the representative by `mem_cosetClasses_of_finite`.
For a full lattice the weighted Fourier condition uses Haar probability
on the real torus and smoothness of the imaginary restriction. It implies
the second requirement by `weighted_mem_heightClasses`.

The recursion and estimates are modeled on Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue* II, VIII.1.5(1),
p. 946, VIII.1.7(1),(3), p. 951, and VIII.1.8(1), p. 952. In the compact
recursion the lower compact theta rows applied to compact constant
terms are subtracted from the weighted row. For `periodizable_compactTheta`
apply `compactTheta_mem` to the inverse image of the intersection above
under the common projection. For `periodizable_theta_difference`,
`theta_mem` carries the intersection through stable subtraction and the
endoscopic sum. Subtract the ordinary row in the same submodule.
The formulas are VIII.2.2(1), p. 957, and VIII.3.1(1),(2), p. 961,
with the corresponding decay assertions in VIII.2.4, p. 960, and
VIII.3.1(4), p. 962. As in `ThetaSchwartz`, the coefficients use
`Coefficient.iLevi` with ambient datum first and Levi datum second,
cast from rational to complex. This argument requires compatible rows
in one target. It leaves their realization and the initial estimates
as inputs.

## Passage to central character

`orbitalTranslation_chart` verifies the translation laws on
`centralOrbitChart`. Its indices are pairs of a central element and a
base orbit. For the height use multiplication in the group. For the
value, translating the test cancels the new central factor inside the
same orbital integral with the same quotient measure.

Write \(a\) for a lift of the difference, \(c\) for a class compact
modulo \(Z\), and \(\phi\) for the equivariant almost compact test.
Following the unnumbered central integrals of VIII.2.2, pp. 957–958,
assume on indices \(i\) meeting every orbit of central translation that
\[
 \phi(i)+\int_Z\omega(z)\,a(zi)\,dz=c(i),
\]
where parentheses denote orbital evaluation. `correction_of_values`
uses `eval_orbitalPeriodization` to recognize the integral, then
equivariance and separation to obtain an equality of classes. The Haar
measure is the one in the identity. The corresponding sum of matching
distribution coefficients carries the volume of the kernel of the
central height. `rapid_orbitalPeriodization` gives the bound for this
term in the quotient norm.

`rapid_of_periodized_correction` applies `rapid_central_unitary` to
the equality. It assumes irreducibility, admissibility, unitarizability,
the prescribed scalar action, a virtual expansion, the central power
condition, and cuspidality on the ordinary component classes. It gives
rapid decay for the actual distribution of the representation on
slices of \(\phi\) along any section of \(L\) modulo `centralPeriods`.
