# Central projection for arbitrary coefficient spaces

`exists_centrallyCovariant_with_stableOrbitalValues_and_traces` starts
with a smooth real test having compact support on the norm-one group
and covariance by a character \(\chi\) on the positive split centre.
The finite-dimensional coefficient representation has central
character \(\chi\) on the full real centre. For a fixed Haar measure
on the norm-one group, the input test satisfies the stable orbital
formula and has integrated trace \(\operatorname{EP}(P)/N\) on each
real representation \(P\) of central character \(\chi^{-1}\), with
the quotient interpreted in \(\mathbb C\). The theorem produces a
test with full central covariance and the same two formulas.

If the complex coefficient space is nonzero,
`continuous_coefficientCharacter_of_nontrivial` obtains continuity of
\(\chi\) by evaluating the coefficient action at a nonzero vector
and then applying a linear functional taking value \(1\) on that
vector. Inversion is continuous on its nonzero complex values,
giving continuity into \(\mathbb C^\times\). The output test is the
weighted central average for Haar probability measure on the compact
norm-one centre. Full covariance and the two identities follow from
the corresponding central average lemmas.

`TestFunction.zero` is the identically zero smooth test, with empty
support and split-centre covariance for every central character.
If the coefficient space is zero, every coefficient trace is zero.
The relative cohomology groups are subsingletons because their
cocycles take values in the zero tensor product, so the
Euler–Poincaré characteristic also vanishes. The zero test then
satisfies full covariance, the stable orbital formula with zero
individual orbital integrals, and the trace identity with zero
integrated operator.

The compact-centre integral is derived from the projection described
in [HarrisTaylorCMKottwitzTraceSides.md](HarrisTaylorCMKottwitzTraceSides.md).
In Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), printed p. 659,
Lemmas 3.1–3.2 give the real stable orbital and packet-average trace
formulas. Equation (4.1) and Lemma 4.1 on printed p. 660 give the trace
formula and its regrouping by stable classes.
