# Simultaneous transfer of two stable Lie values

Fix a nonstandard isogeny $\psi$ with common action $\rho$ and Levi pair
$M$. In one local field a `PairedLieEvaluation` specifies the toral units,
the bijection $j$ induced on regular stable parameters and a regular Lie
tower at each parameter on either side. The complex values $S(b),T(jb)$
must be evaluations with corresponding centralizer measures in the sense
of `RegularLieTower.MatchedValues`. This allows different choices of
measure at different parameters. The equation to be transferred is

$$ S(b)=\rho.\mathrm{coefficient}(M)\, T(jb). $$

`IntegralIdentity` restricts this equation to integral regular $b$.
`Supported` requires geometric support for every tower in both families.

`PairedTransferStatement` takes two such evaluations $X,Y$ over fields
with compatible label coordinates $P,Q$ over the same finite field $k$.
Thus the residue cardinalities are both $|k|$. Assume
$\operatorname{char} k > \mathrm{pairedPrimeBound}(\psi)$.
The two parameter bijections satisfy `PairedMatching`. For a match of
first parameters $b,c$, the reduction masses of all four tori agree.
These conclusions use only the label and measure comparisons.

The additional hypothesis `PairedLieEvaluation.OrdinaryComparison`
requires `RegularLieTower.OrdinaryComparison` for **each** datum between
the two fields. In particular the ordinary comparisons at related nodes
on the integral locus are inputs. The statement does not supply the
analytic comparison of ordinary orbital integrals.

With these inputs, for every integral $b$ and match $c$ there exists a
single $a>0$ such that

$$ (S_Y(c),T_Y(j_Y c))=a\,(S_X(b),T_X(j_X b)). $$

The factor may depend on the match. Consequently the integral identities
are equivalent. With support in the destination field an integral
identity implies the full regular identity there, in either direction.
With support in both fields the full regular identities are equivalent.

This formulation combines the graph and coverage assertions of
`PairedMatchingStatement`, the equal reduction masses for corresponding
Haar measures, and `RegularLieComparisonStatement` applied twice.
`RegularLieNormalizationStatement` accounts for the common change of
measure within each pair, so the coefficient in the equation is unchanged.
