# The Cartan lattice on a finite cover

At a proper maximal cut the fundamental Cartan direction is the diagonal
uniformizer on the first block and identity on the second. Its lift
raised to the \(n\)-th power acts as a central element of the
covered two-block Levi. Two such lifts commute when raised to that
power, since their commutator before taking powers lies in the central
group of \(n\)-th roots of unity.

`kpCartanLattice` takes the product of integral powers of these commuting
elements. Projection sends it to the diagonal matrix obtained
by adding the fundamental gap tuples, with each gap multiplied by \(n\). On nonnegative coordinates the lattice element lies in
the centre of the covered diagonal torus and projects to block scalars of
increasing valuation (`kpCartanLattice_dominant`). This is the lattice
of the Cartan coefficient estimate in the sufficient direction of Ban and
Jantzen, Theorem 3.4 (printed p. 326), for the standard general linear
chamber and its explicit central lifts.

`exists_kpCartanLattice_cover` is stated for \(\mathrm{GL}_r(F)\) over a
nonarchimedean local field \(F\), with positive rank \(r > 0\), a central
cover with coefficients in the \(n\)-th roots of unity of \(F\), the
hypothesis that \(n\) is invertible in \(F\) (that is,
\((n : F) \neq 0\)), and the topology of the cover supplied by local
splitting data for the projection. The last two hypotheses make the
projection proper, so the inverse image of the integral subgroup
\(\mathrm{GL}_r(\mathcal O_F)\) is a compact open subgroup \(K\). The
theorem gives such a \(K\) and a finite set \(S\) of diagonal lifts with
every element of the cover equal to \(k_1\,\tau(d)\,t\,k_2\,z\), where
\(\tau(d)\) is the lattice element of a tuple \(d\) of natural numbers,
\(k_1, k_2 \in K\), \(t \in S\) and \(z\) lies in the centre. The lattice
uses \(n\)-th powers of the ray lifts, and the covering divides each
nonnegative gap and the last diagonal exponent by this coefficient
parameter \(n\). When \(F\) has fewer than \(n\) distinct
\(n\)-th roots of unity, \(n\) can differ from the degree of the cover. The gap quotients give the
nonnegative lattice coordinates. The remainders give a finite set of
diagonal lifts. The quotient of the last exponent gives a scalar
\(n\)-th power, which has a lift in the actual centre. The central
kernel absorbs the discrepancy between different lifts of the same Cartan
product. This is the covering form of the Cartan decomposition of a
finite central extension in Ban and Jantzen, Lemma 2.9 and
Proposition 2.10 (§2.4, printed pp. 319–320), which pull the linear
decomposition back through the projection.
