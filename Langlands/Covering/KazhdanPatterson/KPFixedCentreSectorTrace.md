# Ambient central traces and word moments

`HasKPSectorTrace` records a trace-class operator on the split-centre automorphic quotient with a prescribed trace. It must realize the cutoff integral of a central test with the given local factors. The test shares its central character and central measure with the reference test. Its representative and cutoff can depend on the factors.

This is an internal way to apply the discrete sector expansion to several products. `HasKPSectorWeights.reference` changes the reference by transporting the character and measure equalities. Given a sector expansion and compatible central data, `HasKPSectorTrace.weights` uses `RealizesCut.sectorWeights` on the witnessing test and makes this change of reference.

`KPTraceCentralTest.RealizesCut.wordMoment` starts with a trace-class reference operator and a second trace as above. Outside a finite set the factors agree. On that set one assumes supported replacements with multipliers given by the local subwords. Apply `HasKPSectorWeights.wordMoment` to the two expansions. This gives a convergent sum of the original diagonal weights multiplied by the global word, equal to the second operator trace. Existence and trace class of the changed operators remain hypotheses.
