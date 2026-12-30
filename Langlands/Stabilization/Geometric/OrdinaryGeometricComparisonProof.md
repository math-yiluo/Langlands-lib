# Combining level induction and trace induction

`ordinaryGeometricComparison` proves `OrdinaryGeometricComparisonStatement`.
The proof uses the coefficient comparison of Proposition 10.3 and Corollary
10.4 to supply the orbital stability hypotheses for the trace recursion in
Theorem 10.1 of James Arthur, *A stable trace formula I. General expansions*,
§10, pp. 130–141 (`arthur-stable-trace-formula-I`,
SHA-256 `16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`).
The two inductions use the same solution of the coefficient recursion.

## Orbital stability on smaller groups

Apply `ordinaryLevelInduction` on $Q$. For each member of $Q$, the
closure hypothesis gives membership in $Q$ and `GlobalOne` at every
immediate proper auxiliary setting. Membership supplies `Products` there.
At each $i\in Q$ the resulting `StableLevels.Result` gives the level
formulas (10.10)–(10.11). Applying its last implication to `Products`
at $i$ gives `GlobalOne i → GlobalOnePrime i`.

Fix $i\in P\subseteq Q$. For each proper Levi the hypotheses specify
$m\in Q$ satisfying `GlobalOne` and identify its coefficient problem
and Levi system with those of the given Levi. Projecting this equality
of dependent pairs onto the first component transports the orbital
residual stability in `GlobalOnePrime m` to the Levi. For an immediate
auxiliary group, apply the same implication at its setting and use the
quasi-split structure supplied by transfer.

These two stability assertions, the nonzero Levi weights, the local
conditions on auxiliary groups, the invariant expansion, support and
row identifications give `TraceData.Inputs`. Now `ordinaryTraceInduction`
gives a unique trace family on $P$ and the expansions for every solution.

## Restoring the orbital terms

Suppose now that `GlobalOne` holds at $i$ itself. By `GlobalOnePrime`
the endoscopic orbital form equals the supplied invariant orbital form
on every test. Adding this term back in (10.3) gives
\[
 I^{\mathcal E}(f)=I_{\rm orb}(f)+\operatorname{endoscopicSum}(f).
\]
When the group is quasi-split and `StableLocal` holds at $i$, the proper
data vanish in (10.4). Thus (10.5) gives
\[
 S^G(f)=S^G_{\rm orb}(f)+\operatorname{identitySum}(f).
\]
The trace stability criterion then transfers the stability of
$S^G_{\rm orb}$ from `GlobalOnePrime` to $S^G$.

For `SL2Diagonal`, `ordinarySL2` identifies the weighted orbital and
transferred terms with the same stable expression $s(f)$. The Weyl
ratio $|W_0^M|/|W_0^G|$ of pp. 135–136 is $1/2$ since the diagonal
torus has trivial Weyl group and the ambient Weyl group has order two.
The uniqueness in `ordinaryTrace` identifies the trace computed by
`ordinarySL2` with the value of the given family since both have the
same lower traces and invariant distribution. Using (10.2) and adding
back the orbital terms in the two half-weighted differences yields
\[
 I(f)=I_{\rm orb}(f)+\tfrac12 s(f),\qquad
 S^G(f)=S^G_{\rm orb}(f)+\tfrac12 s(f).
\]
This specialization does not require `StableLocal` at $i$.
