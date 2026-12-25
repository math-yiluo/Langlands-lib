# Proof of the geometric coefficient recursion

`Langlands.Stabilization.Geometric.coefficientRecursion` proves
`CoefficientRecursionStatement`. The calculation uses the two changes of
basis of James Arthur, *A stable trace formula I. General expansions*, §5,
p. 75, (5.3)–(5.5), for the ordinary and elliptic equations in §7,
pp. 92–94, (7.1)–(7.4). The conjuncts of the statement are proved by the
private lemmas `rank_lt`, `expansion_eq`, `inverse_eq`, `quasi_split`,
`elliptic_subset`, `residual_support` and `endoscopic_support` in the
namespace `CoefficientFamilies`; the evaluation on matching tests is proved
in the final theorem itself.

**Descent of the induction rank** (`rank_lt`). The condition
`GlobalKGroup.Smaller` holds for every pair of components, hence for the
representatives `H.nonempty.some` and `G.nonempty.some` used to define
`inductionRank`. A drop of derived dimension decreases the rank even if the
quasi-split flag changes, since the dimension is doubled. In the equal
dimension case the auxiliary group is quasi-split and the source is not, so
the ranks are `2n` and `2n + 1`. This is applied to the auxiliary group of
every proper representative through its field `smaller`.

**Evaluation on matching tests.** For a pair in the fibre over a part,
the hypothesis `MatchesBasis` of the corresponding auxiliary transfer,
evaluated at the stable auxiliary index of the pair and a pair of matching
tests, gives the value of that auxiliary basis form at the auxiliary test
as the value of the image extended basis form at the original test. The
defining equality of the image in the fibre selects this case of the
match, and the pullback of the pair is by definition the extended basis
vector at its image.

**Coordinates on one part** (`transfer_apply`, `inverse_apply`,
`change_coordinates`, `proper_apply`). On a fixed semisimple part, the
transfer entry `D.transfer ⟨p, δ⟩ ⟨p, γ⟩` is the coordinate of the extended
basis vector `D.B p δ` in the orbital basis `D.A p`, and
`D.inverse ⟨p, γ⟩ ⟨p, δ⟩` is the coordinate of `D.A p γ` in `D.B p`. A
coordinate of a finite linear combination of basis vectors of one basis in
the other basis is the corresponding sum of products of coefficients with
the change-of-basis entries. Applied to the finite linear combination
`properSum` defining the proper contribution, for either range of
coefficients, a coordinate is the sum of weights times lower coefficients
times the coordinates of the pullbacks.

**The two formulas** (`expansion_eq`, `inverse_eq`). In the orbital basis
the coordinates of the pullbacks are the transfer entries. Hence, for every
proposed residual vector `b`, the orbital coordinates of the proper
contribution plus, in the quasi-split case, the distribution with extended
coordinates `b` are the values of `expanded`; at the chosen residual this
is the forward formula for `endoscopicCoordinates`. In the extended basis
each pullback has a single coordinate equal to one. Subtracting the proper
contribution from the invariant vector, and taking its extended coordinates,
gives the inverse formula for `residualCoordinates`.

**Quasi-split uniqueness** (`quasi_split`). In the quasi-split case the
orbital equations for `b` say that the proper contribution plus the
distribution with extended coordinates `b` has orbital coordinates equal to
the invariant input. Using that the two coordinate maps are linear
equivalences, this is equivalent to equality of `b` with the residual. The
residual therefore solves the equations, and it is the unique finitely
supported solution; no vanishing of its unstable coordinates is assumed.
Comparing the two finitely supported vectors coordinatewise gives the form
with `expanded`.

**Elliptic support** (`elliptic_subset`, `residual_support`,
`endoscopic_support`). For an elliptic orbital index, the diagonal entry of
the composite change of basis from the orbital basis to the extended basis
and back is one. Every extended index occurring in the inverse row of this
index lies in the extended elliptic set `ΔEell`; if the orbital index lay
outside `ΓEell`, every transfer entry in the sum computing the diagonal
entry would vanish, and one would equal zero. For the remaining support
assertions, assume `EllipticInputs`. Outside `ΔEell`, both sums in the
inverse formula vanish term by term: an invariant elliptic index in the
support has an inverse row vanishing there, and each pair with nonzero
lower elliptic coefficient lies in `lowerEll`, so its image differs from
the given index. The forward formula then vanishes outside `ΓEell`: the
proper terms because the images of such pairs lie in `ΔEell`, and the
quasi-split summand by the residual support bound just proved.
