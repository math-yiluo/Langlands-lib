# Unitary nondegenerate limits of discrete series are tempered

`NondegenerateLimitTemperedStatement` says: let \(H\) be a linear real
reductive group with norm-one group \({}^{0}H\) (`R.zeroGroup`) and a Haar
measure \(\mu\) on \({}^{0}H\). Let \(\delta\) be a Hilbert representation of
\(H\) that is a nondegenerate limit of discrete series (`IsNondegenerateLimit`)
and is unitary in its given inner product (`HilbertRepresentation.IsUnitary`).
Then \(\delta\) is tempered on \({}^{0}H\) for \(\mu\) (`IsTempered`): it is
unitary on \({}^{0}H\), and the coefficients of its \(K\)-finite vectors lie in
\(L^{p}({}^{0}H,\mu)\) for every \(p>2\).

The file states this and does not prove it. It is the input that the
limit-of-discrete-series case of `BasicImaginaryTemperedStatement` needs:
there the inducing representation of a basic datum (`IsBasicData`) is either
an irreducible discrete series or a unitary nondegenerate limit, and the
discrete-series case is tempered by `isTempered_of_isDiscreteSeries`.

## Why it holds

`IsNondegenerateLimit` asks that \(\delta\) be irreducible and that its space
be an internal direct sum of finitely many closed \(H^{\circ}\)-invariant
subspaces \(V_i\), each carrying a limit of discrete series of the identity
component \(H^{\circ}\) (`IsLimitOfDiscreteSeries` for `R.identityComponent`)
with nondegenerate data (`IsNondegenerateParameter`).

1. *Connected case.* For connected \(H^{\circ}\) with a compact Cartan
   subalgebra, a limit of discrete series with nondegenerate data is
   irreducible, unitary and tempered: Knapp (1986), Theorem 12.26 (a) and (b),
   printed p. 460, and Corollary 12.27, printed p. 461. The predicate
   `IsLimitOfDiscreteSeries` fixes the Harish-Chandra module of each \(V_i\)
   as the image of a discrete series under the tensoring functor, so each
   \(V_i\) has the irreducible Harish-Chandra module of a tempered limit.
2. *Unitary equivalence.* Since \(\delta\) is unitary, each \(V_i\) is an
   irreducible unitary representation of \(H^{\circ}\) whose Harish-Chandra
   module is that of a tempered limit. Infinitesimally equivalent irreducible
   unitary representations are unitarily equivalent: Wallach (1988),
   Theorem 3.4.11, printed pp. 85–86. Hence the \(K^{\circ}\)-finite
   coefficients of each \(V_i\) lie in \(L^{p}(H^{\circ})\) for every
   \(p>2\).
3. *Cross terms.* The orthogonal projection onto \(V_i\) commutes with
   \(H^{\circ}\). Its restriction to \(V_j\) is an intertwiner between
   irreducible unitary representations, so it is zero or a multiple of a
   unitary equivalence. Hence every \(K^{\circ}\)-finite coefficient of
   \(\delta\) on \(H^{\circ}\) is a finite sum of \(K^{\circ}\)-finite
   coefficients of the \(V_i\).
4. *The whole group.* A compact Cartan subalgebra contains the centre of the
   Lie algebra, so the split part of the centre is zero. Then \({}^{0}H=H\),
   and \(H=K H^{\circ}\) with finitely many cosets. A coefficient
   \(g\mapsto\langle v,\delta(k h)w\rangle\) with \(k\in K\) equals
   \(\langle\delta(k)^{-1}v,\delta(h)w\rangle\), where \(\delta(k)^{-1}v\) is
   again \(K\)-finite. The Haar measure on \({}^{0}H\) restricts to a Haar
   measure on the open subgroup \(H^{\circ}\), so the \(L^{p}\) bounds on
   \(H^{\circ}\) give the bounds on \({}^{0}H\).
