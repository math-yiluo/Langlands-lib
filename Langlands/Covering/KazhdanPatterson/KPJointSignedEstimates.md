# Period estimates uniform in the selected local models

`CoverPeriodModel.HasSignedEstimates` isolates two analytic inputs to the rank-two comparison. Fix the cover period model, the set of selected places, the transfer at infinity and the cutoffs. For every signed pair with cancelling mass, extend the selected finite functions by units and require finite matching and Schwartz regularity as hypotheses. The two conclusions are

* `HasInitialLines` for the transferred covering test before any outside operators are applied,
* `SpectralAsymptotic` with zero discrete term for the signed difference of periods as a function of the cutoff and the outside word.

The definition comes from the hypotheses of `signedComparison_of_periods`. It does not quantify over choices of splittings or Haar measures at the selected finite places. The two conclusions are hypotheses in this file.

`HasSignedEstimates.traceComparison` first obtains smooth level bounds from `HasCofinalSquares` by restriction to smaller compact open subgroups. Given selected covering models and their Haar measures, the proof chooses ordinary Haar measures at the finite places and uses the specified infinite measure and place model. For a cancelling pair, `signedComparison_of_periods` applies using ordinary fixed-level trace class, the projection measure, ordinary period expansion, exhaustion, the radial model and split scalar matching. The unrestricted unit transfer and selected matching give finite matching on the extension by units. The selected Schwartz functions give finite regularity there. The two assumed estimates therefore apply to those extensions and supply the remaining inputs of the period argument.
