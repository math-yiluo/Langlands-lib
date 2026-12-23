# Assembly over linear parameters

`OccurrenceModel` specifies paired packets at the places of the base field,
unramified sets, component maps, the prescribed global character and a finite
type of copies. The action for each restricted occurrence is given by an
integrated `TestAction` on the symmetric Hecke space. The index `O.Index`
retains the copies of occurrences with the prescribed product character.
`O.space` is their external Hilbert sum.

`OccurrenceModel.Matches` requires isometric group actions and simultaneous
representatives for multiplication and adjoints of the integrated operators.
On a spanning set it requires matching at a level, the radius identity,
unramified uniqueness and trivial pairing outside a finite set, and the
factorization and vanishing of the occurrence traces. The weighted endoscopic
component must be the projected tensor trace plus the actual proper Levi
remainder of `HeckeLevi`.

`GlobalAssemblyStatement` works with `G : HeckeSimple F K U N`. It assumes
injectivity of the parameter class map and exclusion of isotypic parts off the
parameter image (`G.Exhaustive`). It uses the stated Hecke, trace and packet
principles, common norms and level character and fullness hypotheses, a counted
discrete spectrum, ordinary Levi data with trivial real parameter space,
local kernel approximation and the two expansions, class identity and matching
hypotheses for each parameter.

The conclusions give `G.Decomposition`, including uniqueness of the parameter
of each isotypic part, and two unordered sums for the same compressed trace at
each parameter. One counts selected occurrences with copies. The other weights
the character of an actual isotypic class by `G.D.mult`. A complex linear
isometric equivalence identifies the full discrete space with the Hilbert sum
over the linear parameters of their spaces `O.space`. The inverse on a single
coordinate has range exactly `G.inside` for that parameter. The integrated
operators preserve the discrete space and act in these coordinates by the
specified occurrence actions on every symmetric test.

This internal reduction combines the parameter decomposition with a separate
packet comparison in each fibre. Its motivation is Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8). The hypotheses leave the occurrence models, localization,
copy counts and stabilized identities to be supplied for the group in question.
Equality on symmetric tests alone gives no identification of individual
representatives inside an outer orbit.
