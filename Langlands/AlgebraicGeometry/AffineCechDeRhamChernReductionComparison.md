# Corrected Chern pullbacks along two reduced morphisms with isomorphic pullbacks

Let \(f\colon X\to\operatorname{Spec}R\) be separated, \(g\colon Y\to
\operatorname{Spec}R\) smooth, and \(I\subset R\) an ideal with \(I^2=0\). Write
\(X_0\) for the reduction of \(X\) modulo \(I\) (`quotientReduction f I`) and
\(r\colon X_0\to X\) for its closed immersion. Let \(U\) and \(V\) be affine open
covers of \(X\) and \(Y\), with \(V\) carrying frames \(e\) of a line bundle
\(L\) on \(Y\) (`CoverTrivialization`).

Let \(m_1,m_2\colon X_0\to Y\) be morphisms over \(R\) (that is,
\(g\circ m_k=f\circ r\)), with chart assignments \(\beta_k\) such that
\(r^{-1}(U_i)\subseteq m_k^{-1}(V_{\beta_k(i)})\). Each gives the system of
local lifts `localPullbacksOfReduction f I hI m_k hm_k β_k hβ_k` used for the
corrected pullback on the de Rham cochains. Assume an isomorphism
\(\alpha\colon m_1^*L\cong m_2^*L\) of the pulled-back line bundles on \(X_0\).

`degreeTwoQuotientPullback_firstChern_eq_of_pullbackIso` states that the two
corrected pullbacks into degree two (`degreeTwoQuotientPullback`) agree on the
class of the first Chern cocycle of \(L\) with respect to \(e\).

## Proof

`exists_congruentPullbackPair_of_pullbackIso` constructs units
\(w_i\in\Gamma(U_i,\mathcal O_X)^\times\) with
\(P^2_{ij}\equiv w_i^{-1}P^1_{ij}w_j \pmod I\) on every overlap
(`LocalPullbacks.CongruentPullbackPair`), where \(P^k\) are the lifted
transitions of the two systems.

1. On \(r^{-1}(U_i)\), the frame of \(m_1^*L\) pulled back from
   \(e_{\beta_1(i)}\) and the frame obtained by transporting the pulled-back
   frame of \(m_2^*L\) along \(\alpha^{-1}\) differ by a unit (their
   transition, `LocalFrame.transition`).
2. Units lift along the reduction \(\Gamma(U_i,\mathcal O_X)\to
   \Gamma(r^{-1}U_i,\mathcal O_{X_0})\) because its kernel is the extension of
   \(I\), which squares to zero (`reductionUnits_surjective'`, from
   `NilpotentUnitReduction.unitsMap_surjective`). Let \(w_i\) be such a lift.
3. Each lifted transition \(P^k\) reduces to the transition of the two
   pulled-back frames of \(m_k^*L\) (`red_pulledTransition`, from
   `localPullbacksOfReduction_reduce_sections` and
   `LocalFrame.transition_pullbackOn`). Transport along \(\alpha^{-1}\) does not
   change transitions (`LocalFrame.transition_mapIso`). Restriction commutes
   with reduction (`red_restrict`). The cocycle rules for transitions
   (`LocalFrame.transition_mul`, `LocalFrame.transition_inv`) then give the
   congruence of units modulo \(I\). The difference of the two sides is
   therefore in the kernel of the reduction on the overlap, which is the
   extension of \(I\) (`quotientReductionMap_appLE`).

`LocalPullbacks.degreeTwoQuotientPullback_firstChern_eq_of_congruentPair`
(from `AffineCechDeRhamSquareZeroChernComparison`) turns this congruence into
the equality of the two corrected degree-two classes.
