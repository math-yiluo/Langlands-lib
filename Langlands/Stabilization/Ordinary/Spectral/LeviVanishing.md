# Noncorresponding Levis in the spectral comparison

Arthur, *A stable trace formula I*, §6, pp. 83–84 and 87–88, prescribes
the spectral versions of (6.2)–(6.3). In §9, pp. 128–129, he defines
(9.15) for Levis on the quasisplit form and gives Corollary 9.4 when
there is no corresponding Levi. Page 144 uses this corollary in the
spectral analogue of the argument on pp. 134–135.

At a site \(X\), `Site.StarLevis` gives inclusions in the star group
of the site's twist. It requires correspondence for all the given Levis
when the source is quasisplit. In that case one supplies the invariant
linear forms at the stable labels. With \(B\) the weighted proper extension
sum, `correspondence` uses these forms for \(I\) on the given test and sets
\(S=I-B\). Otherwise it takes \(I=B\) and uses zero for the unused \(S\).
`formula` proves \(B=I-\epsilon(G)S\). These are formulas for assembling
values. The realization of the invariant forms and the proper extension
data by weighted characters is a separate hypothesis in applications.

For a fixed Levi inclusion and datum, `Realization` specifies data for
`Vanishing.spectralForm`, including the marking, lower stable induction,
splitting and a map to the stable parameters. The central character,
places and geometric test space are those of \(X\). The places are
nonempty by admissibility at an infinite place. `Realization.embed` maps
the extension indices injectively to the marked elliptic support.
`weight` identifies each extension coefficient with `Marking.weight`,
cast to the complex numbers.

`Realization.auxiliary` takes the geometric realization of the level test,
extends it, transfers to the stable quotient and evaluates the lower
form, using zero for irrelevant parameters. `Matches` requires equality
of these values on the image and vanishing of the weighted terms off
the image. `eq_form` sums the pointwise comparisons, extends the sum by
zero, then evaluates the sum of linear maps in (9.15).

`GlobalInput` is `Vanishing.GlobalVanishingStatement` at this marking
and these tests. `zero` applies its spectral part with the indicated
splitting. `StarLevis.vanishing` obtains the input to
`Geometric.LeviCorrespondence` by this argument for each missing Levi.
The global vanishing theorem, the splittings, the parameter and extension
identifications and the omitted-term conditions are assumptions here.
