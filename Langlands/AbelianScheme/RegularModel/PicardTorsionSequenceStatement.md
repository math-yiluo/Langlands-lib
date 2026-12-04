# Picard torsion with a multiplicity-one component

`RegularModelPicardTorsionSequenceStatement` concerns a regular proper
model \(X\) of a smooth proper geometrically connected curve \(C/K\)
and the numerical data \(T\) of its special fibre. Assume some component
has multiplicity one, so that the greatest common divisor of the
multiplicities is one.

The numerical class map \(\operatorname{Pic}(C)\to\operatorname{Pic}(T)\)
is characterized on restrictions of classes \(L\) on \(X\) by taking
the multidegree of \(L\) on the components, dividing each coordinate by
the degree of its constant field over \(k\), and passing to the
cokernel of the degree matrix. `mapAddTorsion` restricts additive maps
to classes killed by a given natural number. For positive \(h\) the
proposition asserts exactness of
\[
0\longrightarrow \operatorname{Pic}(X)[h]\longrightarrow
\operatorname{Pic}(C)[h]\longrightarrow \operatorname{Pic}(T)[h],
\]
with the first map the actual restriction to \(C\). In particular no
residue characteristic condition is needed for this sequence. The
residue characteristic condition enters when restricting a class on
\(X\) to the reduced closed fibre.

The source is the Stacks Project, *Semistable Reduction*, version
`ed88ff78`, literature ID `stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
The Picard group of a numerical type is Definition 4.1 (tag 0C7H,
p. 11). The multidegree map and exact sequence are Lemmas 13.2 and
13.3 (tags 0CAC and 0CAD, p. 49). They depend on the vertical divisor
exact sequence of Lemma 9.5 (tag 0C63, pp. 36–37) and on Lemma 13.1
(tag 0CAB, pp. 48–49), which shows that a class on \(X\) trivial on
\(C\) and of degree zero on every component is killed by the greatest
common divisor of the multiplicities. The assumption of a
multiplicity-one component makes this divisor one, so the coprimality
hypothesis of Lemma 13.3 holds for every positive \(h\).
