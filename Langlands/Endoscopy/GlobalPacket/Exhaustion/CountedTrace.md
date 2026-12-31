# Counted actions on the spectral coefficient slice

`CountedTraceStatement` takes triplet descent, a twisted comparison datum
$U$, and the induction and separation hypotheses for the spectral formula
on its coefficient vector. It yields `U.Conclusion`, including the spectral
identity and existence of a comparison. For **every** such comparison
$A_0$, assume `HeckeSpectralLabels.Data` for the GL parameter system and
automorphic model. One expansion $Y$ simultaneously has `AtParameters`,
the `Single` formula, `HeckeParameterSlice.Result` and the following
property.

Choose the simple sites, ranks and spectra. Assume lower-rank support,
frames and local models of the simple family, and `PrincipalPlaces` at
every simple site. `CountedAtSites` gives the decomposition on the original
display at each site and equality of its closed parameter fibres with
those on the ordinary inducing display. A family of principal matchings
exists. For any such family the systems and rows used below are prescribed
by its lifts at the exact parameter radii in $Y$.

Choose at each site an involution of the GL field, a target, a source and
local packets. Assume `RangeInputs` for the corresponding ordinary model and
these systems and rows. There is **one family of integrated actions** with
both of the following properties.

* `CountedConclusion` holds at every site. The models match on the
  inducing display, with a linear isometric equivalence on the original
  discrete space to the Hilbert sum of the selected copies. It identifies
  the closed fibres and intertwines the locally symmetric tests. Outside
  the admissible range the closed fibre is zero. On that range the adjoint
  cut agrees with the row criterion, retaining the prescribed occurrences
  with the target multiplicity.
* `ParameterTrace` holds for those very models. At all sufficiently large
  levels for each ambient test and matching family, simultaneously in the
  parameter, the ambient coefficient trace has the joint shell expansion.
  The weighted series of traces over the site copies sums to that trace
  less the independent `LevelCorrections.Value`.

This comparison combines `AssemblyResults`, `RangeTransfer` and
`ParameterTrace` for Arthur, §1.5, Theorem 1.5.2 and Mok,
arXiv:1206.0882v5, §2.5, Theorem 2.5.2. It is conditional on the listed
spectral and local hypotheses. In particular the application must supply
the intended sites, arithmetic sources and block presentations, including
the embedding and adjoint sign comparison. It must establish transfer on
the three branches in `RangeInputs`. No individual representative of an
outer orbit is distinguished, and the proper correction is retained.
