# A function with the Dolbeault index as its trace

`Langlands.RealReductive.indexFunctionExistence` proves `IndexFunctionExistenceStatement R`.
Assume `R.IsConnectedRealPoints`, connectedness of `G` and `R.zeroGroup = ⊤`.
For a Hermitian grading, a finite-dimensional `K`-representation with compatible
differential and a Haar measure on `R.zeroGroup`, one smooth, compactly supported,
bi-`K`-finite function realizes the Dolbeault index simultaneously on all
admissible representations of finite length. Its support lies in the prescribed
neighborhood of `K`.

## Proof

Apply `indexFunctionFromRegularizedMeasure` with three theorems.

* `regularizedMeasureExistence` provides the test function for each central `K`-finite
  density with trace supported at one Casimir value.
* `indexMeasureTrace` identifies the trace of the index measure with the Dolbeault index.
* `indexDensity_trace_mul_det` supplies the character and determinant formula as well as
  continuity, conjugation invariance and finiteness of the translate span on `K`.

The reduction decomposes the coefficient representation by the compact part of the
Casimir. For each eigenspace the Dolbeault vanishing theorem gives the trace vanishing
needed for regularization. The finite sum of the resulting functions has the required
trace and retains the support bound. The coefficient space and the Hilbert spaces may
belong to independent universes.

## Source

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291
(1991), §3, Propositions 4 and 5, p. 611. The spectral restriction used there is
Proposition 2 on p. 610. The Lean reduction uses Casimir vanishing to obtain the
single spectral value needed on each summand.
