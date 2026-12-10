# Transport of basic induction data to fine data

`Langlands.RealReductive.FineBasicTransportStatement` states S6.2′ for a
linear real reductive group with `IsConnectedRealPoints`. The input is a
parabolic pair `P` and basic inducing data `(δ, ν)` at any complex
exponent. The conclusion gives fine data `(P', δ', ν')` and a continuous
complex-linear intertwining equivalence of the normalized induced
representations.

The refined split subgroup and split Lie algebra contain their original
counterparts. The exponent `ν'` restricts to `ν` on `𝔞` and has zero real
part on `𝔞' ∩ 𝔪`, with the intersection taken in the common real
algebra. For each Haar measure on `G` and ordinary compactly supported
smooth test function there is a common trace value for the two operators.
For a fixed minimal parabolic pair, some element of `K` conjugates the
refined parabolic to one containing that minimal parabolic.

Apply the globally unitary tempered embedding S6.2(a) on the Levi
`L = M × A` to `δ` extended trivially across `A`. This gives fine data
with an imaginary exponent that vanishes on `𝔞`, since `A` acts
trivially. Restore the character `exp ν` and apply induction in stages
as in S5.2 to obtain the refined exponent and the equivalence.
Knapp, *Representation Theory of Semisimple Groups* (1986), §VII.2,
formula (7.5), printed p. 171, gives the induction-in-stages formula.
The refined zero Levi is computed in the same centralizer
of `A'` in `L` and `G`, so its fineness condition is unchanged.
Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes
de Lie réductifs. II* (1990), printed p. 194, use fine data from
parabolics containing a fixed minimal one and record that the trace
depends on the Levi data. Their §2.1, printed p. 198, supplies the
unitary embedding used in this derivation.
