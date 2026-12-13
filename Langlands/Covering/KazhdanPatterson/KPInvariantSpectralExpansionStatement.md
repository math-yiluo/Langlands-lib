# Simultaneous spectral expansion for the KP comparison

## Scope

`KPInvariantSpectralExpansionStatement` formulates a sufficient global input for separating metic cuspidal terms. The model is the comparison at fixed norm and the subsequent spherical Hecke argument in Mezo, *Comparisons of general linear groups and their metaplectic coverings II* (2001), equation (45) and §13, pp. 572–575. The statement retains Mezo's Assumption 1 and omits Assumption 2 (p. 527). A proof would therefore have to justify the required comparison independently of that extra hypothesis.

The formulation records spectral consequences. It does not specify geometric distributions, identify the real labels intrinsically with norms, or prescribe the full invariant trace formula. In the model one can use a common label for norm $t$ on the covering side and norm $nt$ on the linear side.

## Statement

Fix the cover and quotient data of `KPCuspidalFixedNormTraceStatement`. The finite exceptional set may be chosen before selecting an individual cuspidal realization. For any larger finite set $V$, compatible local splittings and Haar measures, and orthogonal decomposition $B$ of the discrete spectrum, `KPSphericalCuspidalFamily` indexes pairs of

* a metic cuspidal realization with trivial split central action and spherical archimedean component, and
* an attached system with exceptional set contained in $V$.

For each pair $i$, the fibre consists of the genuine summands of $B$ lifting to the realization at every finite place outside $V$. One chooses a common archimedean Haar measure and, for each pair and each submodule of the quotient $L^2$ space, an irreducible unitary representation, integrated operators, and a real label. The data on submodules outside the fibres serve only as placeholders.

For every label, product of anti-genuine finite tests on $V$, and smooth compact archimedean kernel, there must be a `KPFiniteSatakeExpansion`. This asks for two equal convergent sums for every finite collection of spherical tests outside $V$, with the local parameter and isobaric support conditions of `KPSatakeExpansion`. The discrete coefficient vanishes outside the genuine summands of $B$. Two prescriptions apply simultaneously to all pairs $i$.

* On a member of its fibre, the discrete coefficient is the product of the local distribution characters of any supplied irreducible admissible isotypic components, times the trace of the integrated archimedean operator, and is zero for a different label.
* At its cuspidal singleton, the linear coefficient is given by the same rule with the local characters of the specified lifts of the linear components, whenever these lifts are supplied. The archimedean operator and label are those of $i$.

## Reduction

`kpCuspidalFixedNormTrace_of_invariantSpectralExpansion` proves the implication to `KPCuspidalFixedNormTraceStatement`. Choose an attached system by `cuspidalSpectralAttachmentExistence` and enlarge the exceptional set by its exceptional places. The realization and system now form an index for each allowed $V$. Restrict the archimedean data to that index and its fibre. For a fixed label and tests, apply `KPSatakeExpansion.specialize` at the index. The system gives the required Euler identities by definition. The coefficient prescriptions give the discrete terms directly and supply the linear term with the sign reversed after subtraction, including when the label differs. `KPHeckeExpansion.toMoment` finishes the reduction.
