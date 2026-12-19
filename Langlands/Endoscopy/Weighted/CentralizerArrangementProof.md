# The root arrangements of the centralizer descent

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §4.3, pp. 142–143. The root system of \(\tilde G\) relative
to \(A_{\tilde M}\) and the root system of the connected centralizer \(D\)
relative to \(A_R\) lie in one Euclidean space. The form on \(\mathfrak a_R\)
extends the form on \(\mathfrak a_{\tilde M}\), and the kernel in
\(\mathfrak a_R\) of the \(\theta\)-fixed characters of \(M\) is orthogonal to
\(\mathfrak a_{\tilde M}\).

## The theorem

`centralizerArrangement : CentralizerArrangementStatement.{u, v, w, w'}`
proves the proposition `CentralizerArrangementStatement` of
`Langlands.Endoscopy.Weighted.CentralizerArrangement`. For every
nonarchimedean local field `F`, twisted hyperspecial Levi data `T`, prime-to-`p`
point `P` with connected centralizer `D`, model `C` in good position and Levi
subgroup `L` of `D`, there is a `CentralizerArrangement` of `L`.

## The proof

The proof applies `centralizerArrangement_of_inputs` (from
`Langlands.Endoscopy.Weighted.CentralizerArrangementReduction`) to the proofs
of its five hypotheses, the propositions of
`Langlands.Endoscopy.Weighted.CentralizerArrangementInputs`:

- `twistedCocharacterFormStatement`
  (`Langlands.Endoscopy.Weighted.TwistedCocharacterFormProof`) proves
  `TwistedCocharacterFormStatement`, the invariant quadratic form on the
  cocharacters of `G`;
- `twistedRootDatum` (`Langlands.Endoscopy.Weighted.TwistedRootDatumProof`) proves `TwistedRootDatumStatement`, the
  relative root datum of \(\tilde G\) with the torus \(A_{\tilde M}\);
- `centralizerRootDatum`
  (`Langlands.Endoscopy.Weighted.CentralizerRootDatumProof`) proves
  `CentralizerRootDatumStatement`, the relative root datum of \(D\) with the
  torus \(A_R\) and the map \(A_{\tilde M}\to A_R\);
- `centralizerCentralDirection`
  (`Langlands.Endoscopy.Weighted.CentralizerCentralDirectionProof`) proves
  `CentralizerCentralDirectionStatement`: the central directions of `G` are
  central in `D`;
- `centralizerOrthogonality`
  (`Langlands.Endoscopy.Weighted.CentralizerOrthogonalityProof`) proves
  `CentralizerOrthogonalityStatement`, the orthogonality of the extended form.

`CentralizerArrangementReduction.md` describes how the Euclidean space, the
root realizations and the fields of the arrangement are built from these
inputs.
