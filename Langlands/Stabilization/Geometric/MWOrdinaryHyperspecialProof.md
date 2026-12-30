# Comparing the MW distributions through a common enlargement

`Langlands.Stabilization.mwOrdinaryHyperspecial` proves
[`MWOrdinaryHyperspecialStatement`](MWOrdinaryHyperspecial.md). This is
an implication with eight premises. For a number field \(F\), a finite
set of places \(V\) and a system \(S\) satisfying `OrdinaryUnitInputs`,
it gives `S.HyperspecialStatement`. Thus for related inner entries
\(i,j\) and the same MW stable class represented by \(O,R\), the result
is `HEq (S.SA i O) (S.SA j R)`.

## The two evaluations at the original places

Fix the `OrdinaryPair` provided for \(i,j\). Write \(B_{a,p}\) for the
orbital invariant block minus the proper endoscopic sum on a geometric
part \(p\) in ordinary problem \(a=1,2\). Both are linear forms on the
same space of tests at \(V\).

`RelatedLevels` identifies the two MW test spaces. After substitution,
linear map extensionality in `dist_heq` reduces the claim to equality of
evaluations on equal test classes \(f,g\). The `original` hypothesis
fixes a finite set \(P\) of parts for \(O,R\) before the tests are chosen.
For \(f,g\) it supplies a **single** ordinary test \(t\) at \(V\) with both
`RestrictionFromUnits` witnesses. This allows \(t\) to depend on the MW
class even when a geometric part contains several such classes.

Apply `OrdinaryRecursionStatement` to each family's extracted coordinates
to obtain matching of its proper transfers. `MWUnitTransferStatement`
then gives an `OrdinaryRestriction` on each side, using the respective
matching data for the same \(t\). The first conclusion of
`OrdinaryRestrictionStatement` gives
\[
 \mathrm{SA}_i(V,O)(f)=\sum_{p\in P} B_{1,p}(t),\qquad
 \mathrm{SA}_j(V,R)(g)=\sum_{p\in P} B_{2,p}(t).
\]
It suffices to prove equality of the two linear forms for each \(p\).

## The exceptional sets

For each `PermittedSetting`, `checked` replaces \(V_{\rm fund}\) by
\(V_{\rm fund}\setminus\mathrm{extra}\). At every setting in the chosen
collection, `LocalInputs.good` puts the original union of exceptional
sets inside that setting's places together with `extra`. Consequently
every added place either belongs to `extra` or lies outside both original
exceptional sets. In `local_checked` this gives the old place condition
for the same matching tests at all sufficiently large enlargements.
The stable functions are unchanged, so the proof copies all fields of
`ComparisonRows`, including the proper auxiliary data. At the selected
setting `ram` puts \(V_{\rm ram}\) inside \(V\), and `good` puts the reduced
\(V_{\rm fund}\) there as well. This gives `large` with the same solution
and coefficient family.

## A common level for each part

`block_eq` uses the `LargeSetting.Comparison` obtained by applying the
second conjunct of `OrdinaryHyperspecialStatement` to
`HyperspecialIndependenceStatement`. Fix \(p\) and use the given
bijection of stable labels and equality of the corresponding basis
forms. For any finite lower bound \(W_0\), take the finite discrepancy
set \(E_0\) from `integral`. Apply `rows` to \(W_0\cup E_0\) to get
\(W\supseteq V\cup W_0\cup E_0\). The two families agree outside \(W\).
This supplies the agreement needed to use the local coordinates of
`rows` and makes the common enlargements cofinal.

At each added finite place the first twist remains the identity after
base change. `conjugator` applies `UntwistedLevelConjugacyStatement` in
the chosen adjoint quotient. Ordinariness and `levelIn_set` identify
the two level sets with subgroups in the first group's coordinates.
Thus the rational adjoint element \(m_v\) carries \(K_v\) onto \(K'_v\).
For these choices `rows` supplies corrections \(c_v\) stabilizing
\(K_v\), so the action of \(m_v c_v\) still carries \(K_v\) onto
\(K'_v\). The target is open by `levelIn_open`.

## Weighted unit values and all Levi terms

For a pair \(r\) of the common unramified system, write \(a_v\) for the
local action and \(u_v,u'_v\) for the normalized units in the same Haar
coordinates. For pairs in the image of the elliptic table, `ambient`
gives the corrected actions above. For every other pair `auxiliary`
supplies the subgroup transport and openness. In either case `pull_unit`
uses `HyperspecialUnitStatement` with `AdjointInnerHaarStatement` to give
\(u'_v(a_v x)=u_v(x)\). Applying `WeightedTransport.change` to the
second tuple and using function extensionality, `weighted` obtains
\[
 w'_r(k)=J'_r(k,u')
        =J_r(\tau_r k,(u'_v\circ a_v)_v)
        =J_r(\tau_r k,u)=w_r(\tau_r k).
\]
The change of variables for arbitrary test tuples and the transfer
factor identity are inputs. This calculation derives the weighted value
identity for the same class bijection \(\tau_r\).

These two identities give the transport in Arthur’s (8.1) as formulated
in [`HyperspecialIndependence`](HyperspecialIndependence.md). Both `Fits`
witnesses use the same elliptic table at \(W\). Its `none` row represents the full
group, and each `some` row retains a proper Levi with its Weyl ratio,
restriction coordinates and enlarged elliptic coefficients in (10.11).
The comparison therefore gives \(B_{1,p}=B_{2,p}\) with the full Levi
expansion. Evaluating at \(t\) and summing over \(P\) proves the claim.
The localizations at \(V\) and the common tables at cofinal enlargements
remain hypotheses of the deduction.
