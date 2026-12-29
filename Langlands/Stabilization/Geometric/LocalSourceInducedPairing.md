# Cuspidality on induced geometric arguments

Arthur defines cuspidality by vanishing on properly induced arguments
in *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29, and proves the vanishing by descent on pp. 34 and 38–39.
For a specified family of Levi inclusions this module identifies the
regular test for cuspidality with vanishing of the full geometric
pairing on induced arguments. To test all proper inductions, the family
must contain the corresponding Levi inclusions.

## Induction on the domains of the pairing

`SourceCentre.ParameterInclusion` specifies a continuous map from the
smaller Levi's parameter space to the larger one. Its agreement with
the Levi inclusion is required on the common regular set. Evaluation
there and separation prove that the constant term intertwines clopen
cuts, with the lower cut taken on the inverse image. Hence the dual
constant term takes distributions of finite parameter support to ones
supported on the image. Each singleton support at an occupied parameter
is geometric by the hypothesis on rational orbits in `SourceHeight`.
The other singleton supports are zero. This proves
`ParameterInclusion.geometric` by finite decomposition.

`InductionRows` requires separation on the lower common regular domain
and the induction identity there. The ordinary identity follows from
the constant term evaluation. The stable identity uses `stable_induction`.
If all the induced rows vanish on a class, the constant term is killed
by every linear form in the lower row dual, by separation and the
annihilator description of that dual. Together with geometricity this
defines the linear map `InductionRows.induce` on the full argument
spaces of the pairings.

## Vanishing

For `cuspidal_iff_induced`, take a representative of the class with
central character. Cuspidality gives the regular vanishing on every
height component. The annihilator argument kills each summand of the
pairing with any induced geometric argument. Conversely, apply the
assumed vanishing to the lower regular rows. Their images are the
induced rows, and pairing with them recovers regular evaluation.
`Realizes.induced_zero` applies this equivalence and the singular
identity of `Realizes` to the distribution family defining a cuspidal
map.
