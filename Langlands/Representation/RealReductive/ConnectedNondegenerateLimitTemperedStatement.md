# Unitary nondegenerate limits of discrete series of a connected group

The module states two propositions and proves neither.

## The connected case

`ConnectedNondegenerateLimitTemperedStatement` says: let \(G\) be a connected
linear real reductive group (`RealReductiveGroup` with `[ConnectedSpace G]`),
with norm-one group \({}^{0}G\) (`R.zeroGroup`) and a Haar measure \(\mu\) on
\({}^{0}G\). Let \(\mathfrak h\) be a Lie subalgebra of the Lie algebra, and
\(\lambda\) and \(\Delta\) a form and a set of forms on \(\mathfrak h\). Let
\(\delta\) be a Hilbert representation of \(G\) such that

* \(\delta\) is a limit of discrete series of data
  \((\mathfrak h,\lambda,\Delta)\) (`IsLimitOfDiscreteSeries`; in particular
  \(\mathfrak h\) is a compact Cartan subalgebra);
* the data are nondegenerate (`IsNondegenerateParameter`:
  \(\langle\lambda,\alpha\rangle\ne0\) for every simple compact root
  \(\alpha\) of \(\Delta\));
* \(\delta\) is unitary in its given inner product
  (`HilbertRepresentation.IsUnitary`).

Then \(\delta\) is tempered on \({}^{0}G\) for \(\mu\) (`IsTempered`): it is
unitary on \({}^{0}G\), and the coefficients of its \(K\)-finite vectors lie
in \(L^{p}({}^{0}G,\mu)\) for every \(p>2\).

The statement has no irreducibility hypothesis: irreducibility follows from
the other hypotheses (step 2 below).

### Origin and why it holds

* Knapp (1986), Theorem 12.26 (a) and (b), printed p. 460: for a connected
  linear reductive group with a compact Cartan subgroup, the limit of
  discrete series \(\pi(\lambda,\Delta^{+})\) with nondegenerate data is
  nonzero, irreducible and tempered. Corollary 12.27, printed p. 461, states
  that it is unitary and tempered.
* The predicate `IsLimitOfDiscreteSeries` fixes the Harish-Chandra module of
  \(\delta\) as the image of a discrete series under the tensoring
  (translation) functor. For nondegenerate data this is the irreducible
  Harish-Chandra module of Knapp's \(\pi(\lambda,\Delta^{+})\).
* A unitary representation whose Harish-Chandra module is irreducible is
  irreducible. Infinitesimally equivalent irreducible unitary representations
  are unitarily equivalent: Wallach (1988), Theorem 3.4.11, printed
  pp. 85–86. So \(\delta\) is unitarily equivalent to
  \(\pi(\lambda,\Delta^{+})\), and its \(K\)-finite coefficients satisfy the
  same \(L^{p}\) bounds.
* A compact Cartan subalgebra contains the centre of the Lie algebra, so the
  split part of the centre is zero and \({}^{0}G=G\) (for connected \(G\) the
  Library proves this as `RealReductiveGroup.zeroGroup_eq_top_of_isCompactCartan`).

## The reduction

`NondegenerateLimitTemperedReductionStatement` says that
`ConnectedNondegenerateLimitTemperedStatement` implies
`NondegenerateLimitTemperedStatement`, the same assertion for a possibly
disconnected group \(H\) and a nondegenerate limit of discrete series
(`IsNondegenerateLimit`). This splits that theorem into its analytic core,
the connected case above, and the passage from the identity component
\(H^{\circ}\) to \(H\), which is elementary:

1. `IsNondegenerateLimit` decomposes the space of \(\delta\) as an internal
   direct sum of finitely many closed \(H^{\circ}\)-invariant subspaces
   \(V_j\), each a limit of discrete series of \(H^{\circ}\) with
   nondegenerate data. Restricted to \(V_j\), the unitary representation
   \(\delta\) is unitary, so the connected case makes each \(V_j\) tempered.
2. The direct-sum component maps \(P_j\) and the orthogonal projections
   \(Q_j\) onto \(V_j\) commute with \(H^{\circ}\). A coefficient
   \(\langle v,\delta(h)w\rangle\) on \(H^{\circ}\) is the finite sum of the
   coefficients \(\langle Q_jv,\delta(h)P_jw\rangle\) of the \(V_j\), and
   \(Q_jv\), \(P_jw\) are \(K^{\circ}\)-finite when \(v\), \(w\) are
   \(K\)-finite.
3. The compact Cartan subalgebra makes the split part of the centre of the
   Lie algebra zero, so the identity component \(H^{\circ}\) is an open
   subgroup of \({}^{0}H\) and a Haar measure on \({}^{0}H\) pulls back to a
   Haar measure on \(H^{\circ}\). Moreover \(H=KH^{\circ}\) with finitely
   many cosets. A coefficient \(h\mapsto\langle v,\delta(kh)w\rangle\) with
   \(k\in K\) equals \(\langle\delta(k)^{-1}v,\delta(h)w\rangle\), and
   \(\delta(k)^{-1}v\) is again \(K\)-finite, so translating by elements of
   \(K\) moves the bounds from \(H^{\circ}\) to each coset, hence to all of
   \({}^{0}H\).
