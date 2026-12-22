# Signed test families on the covering quotient

`KPTraceCoverData.signedCoverTest` takes the signed source at infinity,
averages it over the split centre, and uses the matching operators in the
signed transfer data. At the finite places it extends the supplied family
by the covering unit and inserts the outside letters of a mixed word. The
result is a function on the split-centre quotient.

`signedCoverTest_spectralAsymptotic` concerns matched selected finite tests.
Assume a covering period model with projection measure, a compact pointwise
exhaustion, radial models and split scalar matching for the archimedean
operators, smooth level bounds, and `HasInitialLines` for the initial test.
Then the normalized covering periods have `SpectralAsymptotic` with the
genuine level trace as discrete term. The normalization multiplies the
word scale by `jointCoverNormalization`.

This specialization of `HasInitialLines.spectralAsymptotic` uses the
continuity and compact support in `signedJointSource_spherical`. The smooth
level bounds give `genuineLevelTraceClass_signed`, so `jointCoverPresentation`
applies to the signed kernel. The selected local matches extend to finite
matching data by tame unit transfer, giving anti-genuineness at the empty word.
The empty list of outside letters leaves the finite test unchanged. No mass
cancellation hypothesis is needed for this spectral expansion.
