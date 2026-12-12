# Proof of the trace comparison for a compact density

`lefschetzDensityTraceComparison` restricts the representation to each integration
subgroup and uses `integratedCompactSupportAction` to obtain bounded integrated
operators. On the compact subgroup every continuous density has compact support.
The map on its integrated vectors realizes `IsDistributionActionValue` for
`densityOperator`.

The multiplier identity in the hypothesis gives equality of the group operator
and the scaled compact operator on the Harish-Chandra space. Admissibility
identifies that space with the dense space of `K`-finite vectors, so the two bounded
operators are equal on the Hilbert space. After composition with `I`, the compact
operator is the one witnessing the compact twisted trace. Closure under scalar
multiplication of the trace-class ideal and scalar linearity of the trace give the
group twisted trace. The scalar comparison follows the use of the multiplier
identity in Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, §7, proof
of Proposition 12, printed p. 616.
