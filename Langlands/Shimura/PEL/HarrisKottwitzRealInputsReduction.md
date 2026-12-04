# The Harris real tests from the four harmonic-analytic inputs

`harrisKottwitzRealInputsReduction` proves
`HarrisKottwitzRealInputsReductionStatement`: for a finite-dimensional
coefficient `ρ`, `HarrisKottwitzRealInputsStatement` implies the Harris real
test function proposition `HarrisKottwitzRealTestsStatement`. The four inputs,
stated in `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`, are the
discrete-series packet at the dual infinitesimal character, the existence of
signed pseudo-coefficients covariant under the full real centre, Kottwitz's
Lemma 3.1 for every such function and the summed form of his Lemma 3.2.

## Proof

The proof applies `harrisKottwitzRealTestsReduction` from
`Langlands.Shimura.PEL.HarrisKottwitzRealTestsReduction`. That theorem derives
the target from `HarrisKottwitzIndividualTests` at one Haar measure on the
norm-one section for each central character \(\chi\) of the irreducible
coefficient. It already supplies the finite positive component count, the
coefficient character, the measures on semisimple stable classes, the
finiteness of the relative cohomology, the stable orbital values of the packet
average and the division of the summed trace by the packet size.

For such a \(\chi\) the proof takes the Haar measure \(\mu\) on the norm-one
section given by `exists_isHaarMeasure_normOne`. The packet input gives \(m>0\)
and a repetition-free family of packet members exhausting the packet. The
existence input, applied to each member, gives by choice a family of test
functions, each covariant under the full real centre by \(\chi\)
(`IsCentrallyCovariant`) and with the signed pseudo-coefficient traces. The
Lemma 3.1 input gives the stable orbital values of each of these functions. The Lemma 3.2 input,
applied to the same packet family and functions, gives the traces whose sum is
the Euler–Poincaré characteristic divided by the component count. These are
exactly the components of `HarrisKottwitzIndividualTests`.

## Source

The deduction follows R. Kottwitz, *On the λ-adic representations associated to
some simple Shimura varieties*, Invent. Math. 108 (1992), printed p. 657 (PDF
p. 5) for the packet and signed pseudo-coefficients and printed p. 659 (PDF
p. 7) for Lemmas 3.1 and 3.2 and the averaged function between them.
[Original article](https://doi.org/10.1007/BF02100620)
