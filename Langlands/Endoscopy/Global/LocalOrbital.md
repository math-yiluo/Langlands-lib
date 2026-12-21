# Local orbital integrals in the ordinary case

Arthur, *A stable trace formula I*, §1, pp. 17–18 and §4, pp. 61–62,
uses the discriminant-normalized orbital integral in transfer. This module
gives the individual local forms on the central-character sections of
[LocalTests](LocalTests.md). For the component \(G_i\) and point \(s\),
`Reg` uses `Component.StronglyRegular` from
[OrbitalClasses](../../Stabilization/Geometric/OrbitalClasses.md), requiring
semisimplicity and a torus as the full scheme centralizer. The orbit index
`Index` retains the component label. In particular one can sum across
components in a transfer row without identifying their rational orbits.

## Measures and normalization

`ordinary` takes the identity automorphism in
[TwistedSpace](../TwistedSpace.md). Thus `stabilizer` is the full point
centralizer. `Measures` uses the evaluation topology, Borel sets, left
and right invariant ambient Haar measures, and
[OrbitMeasure](../SimultaneousTransfer/Centralizer.md) on each orbit. The
latter includes the centralizer measure and the quotient measure \(d\dot x\)
with the [Weil integration formula](../../Analysis/Local/QuotientMeasure.md).
`VolumeOne` imposes mass one on the specified levels. `Converges` is the
absolute integrability hypothesis on the restrictions of the tests. These
are inputs, including when support is only compact modulo the centre.

The two linear forms `classical` and `normalized` are
\[
 O_s(f)=\int_{G_{i,s}(F_v)\backslash G_i(F_v)} f_i(x^{-1}sx)\,d\dot x,
 \qquad I_s(f)=|D^{G_i}(s)|_v^{1/2} O_s(f).
\]
Here `weight` takes the square root of the normalized
[place norm](../../Global/AdelicLocalCharacterNorm.md) of the
[Weyl discriminant](../../Stabilization/Geometric/Admissibility.md), the
lowest nonzero coefficient of the shifted characteristic polynomial on the
Lie algebra. In particular the absolute value at a complex place uses
exponent two. `weight_pos` uses nonvanishing of that coefficient and the
unit-valued place norm. Thus the two kinds of forms detect the same equality
at any given index. `normalized_rescale` uses the integral against a scalar
multiple of a measure to give the exact additional factor when the
quotient measure changes. `tests` uses the line `measureFrame` from
[OrbitRestriction](../SimultaneousTransfer/OrbitRestriction.md) with the
chosen Haar normalization as coordinate one.

## Conjugation and stable summation

`Coherent` specifies measure-preserving transport of the quotient by
\([y]\mapsto [x^{-1}y]\) when \(t=z x^{-1}sx\) with \(z\) central.
Changing variables gives `classical_translate`, comparing the integral at
\(t\) with the integral at \(s\) of the function \(y\mapsto f_i(zy)\).
The two specializations are rational conjugacy invariance and the
inverse-character multiplier for the given central parameter.

For the one-component auxiliary target, `Representatives` is a finite
transversal of rational conjugacy classes in the geometric conjugacy class
of the given strongly regular point. The geometric condition uses the
identity twist of [Auxiliary](../SimultaneousTransfer/Auxiliary.md).
`stableClassical` sums the classical forms over this transversal. `stable`
multiplies by the weight at the original point. Under `Coherent`,
`stable_independent` proves independence by matching each representative
to its rational class in the other transversal. Coverage and uniqueness
give a bijection, and `classical_conj` identifies the summands.
`stableTests` uses these forms to define the stable orbital quotient.
Measure compatibility between different groups in a transfer pair is
separate from the within-group transport used here.
