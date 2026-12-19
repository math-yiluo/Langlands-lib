# Proof of the positivity of the actual negative heights in the centralizer descent

Module `Langlands.Endoscopy.Weighted.CentralizerPositivityProof`.

`centralizerPositivityStatement : CentralizerPositivityStatement.{u, v, w, w'}` proves the
statement of `Langlands.Endoscopy.Weighted.CentralizerPositivity`: Arthur's lemma (Arthur,
*The characters of discrete series as orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6),
in the form used by Waldspurger (2009, §4.3), that for the actual root arrangements and actual
Iwasawa heights of the centralizer descent the negative twisted heights `{-H_P̃(g)}` of every
`g ∈ G(F)` form a positive orthogonal set for `R'` in `𝔞_M̃`, and the negative heights
`{-H_Q(x)}` of every `x ∈ D(F)` form a positive orthogonal set for `R` in `𝔞_R`.

## Proof

Let `CH` be actual height data (`CentralizerHeightData.IsActual`) for an arrangement `A`.

1. `CentralizerHeightData.IsActual.inner_height_eq_zero`
   (`Langlands.Endoscopy.Weighted.CentralizerPositivityCentral`) shows, on both sides, that the
   height `H_S(n)` of a point `n` of a unipotent group `N(S')` is orthogonal to the central
   directions of the Levi space.
2. By `TwistedHeightData.isPositiveOrthogonalSet_neg_height`
   (`Langlands.Endoscopy.Weighted.CentralizerPositivityReduction`) it suffices to show, for
   chambers `S`, `S'` adjacent along `v` and `n ∈ N(S')`, that `-H_S(n)` is a nonnegative
   multiple of `v`; this is `TwistedHeightData.exists_neg_height_eq_smul`
   (`Langlands.Endoscopy.Weighted.CentralizerSide`), applied on each side:
   - on `G̃`: to `CH.twisted`, with the automorphism `δ = T.δ` of `G`, the Levi torus `A.V'`,
     the reflections `A.reflections'` and the Levi space `A.leviSpace'`; the compatibility
     `m ≫ δ = δM ≫ m` is `T.preserves`, and `CH.twisted.θ = T.leviAction` is the map induced by
     `δM` on rational points;
   - on the centralizer `D`: to `CH.centralizer`, with `δ` the identity of `D` and `δM` the
     identity of the Levi subgroup `L.R`, the Levi torus `A.V`, the reflections `A.reflections`
     and the Levi space `A.leviSpace`; here `CH.centralizer.θ` is the identity.

   The groups are connected reductive by `TwistedHeightData.isConnectedReductive`. The
   embedding, pairing and unipotent hypotheses are parts of `IsActual`. The compact group `U.K`
   equals the integral points of the ambient model (`TwistedHeightData.level`), which is
   `T.ambient`, resp. `C.model`, by `IsActual`; it is in adjoint integral position along the
   cocharacters of the Levi torus by `TwistedLeviModel.adjointIntegralPosition_realization`,
   resp. `CentralizerLevi.adjointIntegralPosition_realization`
   (`Langlands.Endoscopy.Weighted.CentralizerAdjointPosition`).
