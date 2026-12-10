# Spherical vectors in the upper-Borel Jacquet module

`sphericalBorelJacquet_fixed_nonzero` gives a nonzero vector in the Jacquet
quotient by the upper unitriangular subgroup of \(\mathrm{GL}_{m+1}(E)\).
The vector is fixed by the intersection of the diagonal subgroup with
\(\mathrm{GL}_{m+1}(\mathcal O_E)\), which consists of diagonals with unit
entries. The theorem applies to any smooth complex representation with
a nonzero spherical vector.

Let \(I\) be the standard Iwahori and \(K_1\) the first principal congruence
subgroup. A spherical vector \(x\) is fixed by both subgroups because
\(K_1\subseteq I\subseteq \mathrm{GL}_{m+1}(\mathcal O_E)\). Take the strictly
ordered diagonal \(g\) whose powers have injective compression at \(I\).
If the Jacquet image of \(x\) were zero, the localization kernel theorem
would give \(e_{K_1}\rho(g^r)x=0\) for some \(r\), using multiplicativity of
compression along the powers of \(g\). Averaging over \(I\) after averaging
over \(K_1\) gives the same result as averaging over \(I\) alone. Thus
\(e_I\rho(g^r)x=0\), and injectivity forces \(x=0\). The actual Jacquet map
sends \(x\) to a vector fixed by the diagonal unit subgroup.

The injectivity step uses Borel's comparison for Iwahori-fixed vectors
(*Inventiones Mathematicae* **35** (1976), Lemma 4.7, p. 248). The kernel step
uses the compact-averaging description of the Jacquet kernel in Casselman's
*Introduction to the Theory of Admissible Representations of p-adic Reductive
Groups* (1995 draft, Proposition 3.2.1, p. 33). The averaging calculation in
the proof of Lemma 4.1.1 and the contraction in Theorem 4.1.2 give the
vanishing after sufficient contraction in Corollary 4.1.3 (p. 38).
The Lean proof applies the vector-wise form
`fixedJacquetMap_kernel_locally_nilpotent`.
