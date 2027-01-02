# Principal transfer from a single pinned GL comparison

The proof of Lemma 7.6.2 in [AGIKMS](https://arxiv.org/abs/2410.13504v3)
uses Corollary 4.5.3 on the smaller mixed parameter. The comparison of
signs enters via Lemma 4.4.4(2). This module gives an internal criterion
for the principal Aubert identity used in the GL factor of this argument.
It isolates the matrix calculations needed for a **single** pair of rows.

Fix a family of Arthur representations and charted keys `Kc` for it and
its swap. Take a row pair `P`, a [pinned realization](MixedCoordinateChange.md)
`A` of its key change, and models `models` for the packet table. One can
use `Kc.realize P` for `A`. The rational chart field and the field of the
Arthur family have the same universe level. The module does not identify
these two fields.

`MixedKeyRows.ChartedKeys.Realization.MatrixData` requires the following data.

* Use the ordered ordinary cuts of the source at component zero and a
  relabeling by the packet rows. The target group scheme of the matching
  datum is connected reductive. The ambient induction agrees with `models`.
* At each standard label, give standard rational parabolic coordinates
  and conjugacy with the cut at the paired label.
* Choose a block Levi for each reflected cut of the actual source complex
  of `A`. Supply [matrix rays](MixedMatrixRays.md) there with the same
  matching datum, source charts and relabeling.

The following implications are conditional on the standard-cut,
conjugation, matrix-ray and source-geometry statements.

1. `MatrixData.principal` obtains preservation of length and reductive
   Levi points from the ordinary coordinates. Conjugation gives finite
   length and orientation for each irreducible. The matrix-ray criterion
   supplies rational rays. Apply the source geometry implication with
   involutivity from the pinned twist to get principal transfer for `A.Y`.
2. `charted` additionally uses [independence of the terminal sign](MixedChartedSign.md).
   For any other pair, replace its scalar by `P.β` and read the resulting
   twisted distribution using `A`. This uses equality of distributions
   without transporting the Levi charts or rays to a new complex.
3. `positive` also assumes the terminal square statement. Forgetting
   coordinates gives both GL matchings. The given pair witnesses existence.
   For every pair use its pinned realization, the square identity and
   `charted` to obtain `MixedAmbientFamily.PositiveRows`.
4. `input` uses the square identity only at `P`, with ECR1 at both keys and
   `MixedImageFactors.Projected` at the source. The invariant-image branch
   of `MixedImageFactors.Input` follows directly from `principal` and
   requires no independence hypothesis.

The criterion leaves the construction of the ordinary models, matrix
rays, transfer data and the row pair as inputs.
