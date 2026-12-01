# Principal unit levels of a nonarchimedean local field

Let \(F\) be a nonarchimedean local field with normalized discrete valuation
\(\nu\) (`discreteLocalValuation F`, values \(\exp(-k)\) for elements of order
\(k\)). This module sets up the filtration \(U_i=1+\mathfrak p^i\) of the units
used in J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
Studies 72 (1971), Appendix, section "Local Fields", printed pp. 166–167 (the
setup before Lemma A.3, where \(U_i/U_{i+1}\) is identified with the additive
group of the residue field).

## Definitions

- `unitLevel F n` is the subgroup \(U_n\) of \(F^\times\) consisting of the units
  \(x\) with \(\nu(x)=1\) and \(\nu(x-1)\le \exp(-n)\). For \(n=0\) it is the
  group of integral units; for \(n\ge1\) the first condition follows from the
  second (`mem_unitLevel_iff_of_pos`). The levels decrease with \(n\)
  (`unitLevel_antitone`).
- `fieldResidue F c` is the residue class of \(c\) in the residue field when
  \(\nu(c)\le1\), and \(0\) otherwise. On elements of valuation at most one it
  is additive and multiplicative, commutes with powers, negation, subtraction
  and natural number casts, vanishes exactly on elements of valuation less
  than one, and is surjective onto the residue field.
- `IsUniformizer F π` says that the unit \(\pi\) has valuation \(\exp(-1)\);
  `localUniformizer F` is one (`isUniformizer_localUniformizer`).
- `grade F π n x` is the residue of \((x-1)/\pi^n\), the coordinate of \(x\)
  on the graded piece \(U_n/U_{n+1}\).
- `oneAddUnit hπ hn c hc` is the unit \(1+\pi^n c\) for \(n\ge1\) and integral
  \(c\).

## Results

For a uniformizer \(\pi\) and \(n\ge1\), the map `grade F π n` restricted to
\(U_n\) is a homomorphism to the additive group of the residue field
(`grade_mul`, `grade_pow`, `grade_inv`, `grade_div`, `grade_one`) whose kernel
is \(U_{n+1}\) (`grade_eq_zero_iff`, which holds for every \(n\)), and every
residue class is the grade of the unit \(1+\pi^n c\) for a lift \(c\)
(`grade_oneAddUnit`, `exists_grade_eq`). Two elements of \(U_n\) with the same
grade differ by an element of \(U_{n+1}\)
(`div_mem_unitLevel_succ_of_grade_eq`).

`le_exp_of_lt_exp` records that the values are discrete: \(\nu(c)<\exp(-n)\)
implies \(\nu(c)\le\exp(-(n+1))\).

The ring-theoretic part holds in any commutative ring. For a prime \(p\),
`add_pow_prime_sub_eq` writes \((1+a)^p-(1+pa+a^p)\) as the sum of the binomial
terms of degrees \(2,\dots,p-1\). Each binomial coefficient
\(\binom{p}{j}\) with \(0<j<p\) is divisible by \(p\), so for a valuation \(w\)
with \(w(a)\le g\le1\) and \(w(p)\le h\), `valuation_add_pow_prime_sub_le`
bounds this difference by \(h\,g^2\). This is the estimate behind the binomial
congruences in the proof of Milnor's Lemma A.4 (printed p. 168). `valuation_natCast_le_one` gives \(w(m)\le1\) for natural
numbers \(m\).
