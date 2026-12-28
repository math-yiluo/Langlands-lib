# Constructing the trace data at \(V=S\)

`GeometricLeviExpansion.ParabolicData.ExpansionInputs.traceData` constructs
`CoefficientFamilies.AdmissibleTraceData` at a level containing a finite
place \(q\). It uses one simultaneous solution of the coefficient recursion
and one `GeometricTrace` for the geometric and spectral sides.

## Geometric expansions

The inputs to `ExpansionInputs.equations` precede the local comparison at
the current dimension in Arthur, *A stable trace formula III*, §2.
The invariant expansion is the proper part of *A stable trace formula I*,
(2.9). In the quasi-split case `quasi` identifies the weighted endoscopic
values with the ordinary ones on the induced ordinary index domain, as
in I, (6.3) and (6.5). `comparison` supplies matching auxiliary tests and
the `LeviComparison` for the gaps between the smaller stable traces and
their orbital terms. These are inputs to the rearrangement for I,
Theorem 10.1.

The other assumptions on proper Levi subgroups are membership in the
same coefficient system, restriction laws, generation of the ordinary
and proper blocks, the induction hypothesis `OrbitalComparison`, nonzero
weights and the weighted support bound. Each Levi has smaller derived
dimension by `LeviInduction.proper`. The proof uses `orbitalSupport` to
obtain ordinary support and coverage of the extended domains. The
induction hypothesis supplies the stable vanishing outside the stable
domain. `Resolved.formSupport` recovers local finiteness from membership
in the simultaneous solution. These facts give the hypotheses of
`ParabolicData.expansions`, hence the three geometric equations.

## After the local comparison

`LocalInputs` supplies ordinary orbital support and the conclusions of
Local Theorem 1′ used in III, §9, p. 128. The weighted comparison is on
all orbital indices, including singular ones. For quasi-split groups
`StableLocal` says that the stable rows vanish on stably null tests and
the rows for proper endoscopic data vanish identically.
`ParabolicRow.ordinary_laws` and `stable_laws` transport these assertions
and the proper Levi coefficient comparisons to the indices of the
parabolic forms. The proof takes the test-independent conclusions of
`ordinary_laws` at the zero test and the weighted conclusion at the
specified test.

At this stage `traceData` also uses the following inputs.

* `RangeInputs` for members with \(q\) in their place set gives the
  admissible coefficient range and coverage by `EqualLevelRange`.
* `EqualLevelDescent` gives the support, translation and descent
  hypotheses on admissible indices, with the stable ones confined to
  quasi-split groups.
* `GeometricTrace.DiscreteData` supplies the spectral reductions and
  comparisons (9.1) and (9.2), with finite support at each norm.
  `DiscreteExpansion.regroup` identifies the three norm sums with
  sums over infinitesimal characters. Absolute convergence follows from
  the spectral reductions.

The finite support of the three full-group geometric sums follows from
`geometricExpansion` applied to the same solution. The stable spectral
reduction and comparison concern only admissible stably null tests.
The constructed stable trace is the invariant trace minus its proper
endoscopic part, exactly the residual trace on a quasi-split group.
