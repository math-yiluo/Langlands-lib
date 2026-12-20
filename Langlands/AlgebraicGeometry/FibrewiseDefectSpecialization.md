# Specialization of the equivariant normalization defect

`Langlands.AlgebraicGeometry.FibrewiseDefectSpecializationStatement`
is a geometric form of the specialization inequality used for Ngô's
strata of constant \(\delta\). It has two parts.

## Geometric specialization

Let \(A\) be a Noetherian scheme and \(X\to A\) a smooth projective family
with nonempty geometrically connected fibres of pure dimension one. Let
\(q\colon Y\to X\) be finite, flat and surjective, étale above an open
which is dense in every fibre of \(X\to A\). These are the hypotheses of
`IsGenericallyEtaleCurveCover q x`. A finite group \(G\) acts on \(Y\)
over \(X\), and \(L\) is a finite free integral lattice with \(G\)-action
\(\kappa\).

For \(a\colon\operatorname{Spec}K\to A\) with \(K\) algebraically closed,
write \(\nu_a\colon Y_a^\nu\to Y_a\) for normalization. The function
`fibrewiseNormalizationDefect` uses the action over \(A\) obtained by
forgetting the map to \(X\). It measures

\[
\Delta(a)=\dim_K
\left((K\otimes_{\mathbb Z}L)^\vee\otimes_K
H^0(Y_a,(\nu_a)_*\mathcal O_{Y_a^\nu}/\mathcal O_{Y_a})\right)^G .
\]

The dual carries the contragredient action. The Lean definition takes the
infimum over choices of normalization equipped with a lifted action.
The first assertion is \(\Delta(a)\leq\Delta(b)\) whenever the image
of \(a\) specializes to the image of \(b\), allowing different algebraically
closed fields at the two points. There is no restriction on the order of
\(G\) in these fields.

## Strata after base change

Let \(r\colon B\to A\) be any morphism and \(S\) a finite frontier
stratification of \(B\) by irreducible locally closed sets. Suppose \(d\)
on the stratum indices satisfies
\(d(S(s))=\Delta(r\circ s)\) at every geometric point \(s\) of \(B\),
where \(S(s)\) denotes the label of its image. Then \(d\) is antitone
for the order in which \(i\le j\) means that stratum \(i\) lies in the
closure of stratum \(j\). For each natural number \(m\), the union
of the strata with \(d\ge m\) is closed and the union with \(d=m\) is
locally closed. Constancy on each stratum is an input to this assertion.

## Mathematical origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Corollaire 4.9.4 (p. 70) expresses the cameral invariant
using the normalization quotient. Sections 5.6.1–2 and 5.6.5 (pp. 100–101)
give stratum constancy, the order inequality and closed unions. Ngô
deduces the inequality from the rigidified Picard group. The formulation
here isolates the geometry of the normalization quotient and generalizes
the specialization problem in `SerreDeltaSpecializationStatement` to
invariants with lattice coefficients.

The idea is to extend the numerator ideal of the generic normalization
inside a discriminant bound over a valuation ring, as in
`Langlands.AlgebraicGeometry.SerreDelta.Closure`. The bound comes from
the curve \(X\), so the action over \(X\) preserves it. The flat limit
gives a partial normalization on the special fibre. Its quotient embeds
in the full normalization quotient there. Fixed vectors are the kernel
of the simultaneous difference maps, whose kernel dimension can increase
on specialization even in positive characteristic. The second assertion
then uses specialization from the generic point of each stratum and the
frontier condition. This is a derived statement. The file contains no
proof of the inequality.
