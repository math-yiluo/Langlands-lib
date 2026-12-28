# Comparison at prescribed finite tuples and real lifts

Use the number-field setting of `RealProductFiniteOrbits`. The radicand
is nonsquare globally and at a nonempty finite family of distinct real
places. At a finite set of finite places use an open region \(W\) in
the ambient coordinates, and let \(w\) run over all norm-one tuples there.
Use group Haar measures, torus measures, non-norm representatives and
compatible regular quotient measures at each real place. Fix Jordan
measures over distinct singular real tuples \(z_j\), and pairs of lifts
projecting to the real samples and to \(z_{\pi(k)}\), respectively.
The index sets of \(j\) and \(k\) are finite. Multiple lifts may have
the same projection.

The functions `finiteGenuineValues` and `finiteAuxiliaryValues` evaluate
the source Jordan sums and the corresponding lifted target sums against
Schwartz–Bruhat tests in the finite coordinates. Write \(p_{j,e}(w)\)
and \(c_k(w)\) for their finitely supported coefficients on finite tuples,
where \(e\) indexes the Jordan signs. Interpolation uses a single finite
linear combination of regular global rows for each finite family of tests.

Put \(m_k=\mathrm{weight}(\mathrm{genuine},\mathrm{roots}(b_k))\).
By `existsUnique_finiteGenuine` every \(c\) admits a unique \(p\) giving
genuine interpolation. For each \(j\), `gather` takes the weighted sum
of \(c_k\) over \(\pi(k)=j\). The proof scales this finitely supported
sum by the Jordan product in `finite_genuine_iff` for each sign vector.
That criterion gives both existence and uniqueness.

For the auxiliary comparison, assume smooth \(\rho_i\), `IsChi` for
each \(\chi_i\), and
\(\mathrm{rootParameter}(\chi_i,x)\,\theta_i(\mathrm{hilbertMap}(x))=1\)
on extension units. Put \(M_k=\mathrm{character}(\rho,b_k)\). The auxiliary
sample may be multiplied by an arbitrary complex unit \(Q(v)\) common
to all tests of the same regular global row \(v\). `finite_auxiliary_iff`
gives the same pointwise Jordan criterion as `finite_genuine_iff` with
target masses \(c'_k(w) M_k\) in place of \(c_k(w)\). Indeed,
`coupled_units_iff` absorbs \(Q\), and `auxiliary_eq` and `read_compare`
give the same sample multiplier on both kinds of tests. At prescribed
lifts `read_compare` leaves the factor \(M_k\) on the target.

Assume also that all torus measures are Haar. Given genuine interpolation
for \(p,c\), `finite_compensation_iff` says auxiliary interpolation for
the same \(p\) and target \(c'\) holds exactly when

\[
\sum_{\pi(k)=j} \big(c'_k(w) M_k-c_k(w)\big)m_k=0
\qquad\text{for every }w,j.
\]

This follows from injectivity of the Jordan weights, whose local factors
are nonzero. In `finite_cancellation_iff`, `twistMass` replaces \(c_k(w)\)
by \(c_k(w)q_k(w)\) for prescribed units. The summand becomes
\(c_k(w)m_k(q_k(w)M_k-1)\). Thus `finite_all_iff` gives equivalence
between preservation of interpolation for **all** \(p,c\) in this
direction and \(q_k(w)M_k=1\) for every \(k,w\). Necessity follows by
taking a single mass at the chosen lift and tuple and using existence
of its genuine Jordan family. Sufficiency follows term by term.

These statements concern a finite set of places. The multipliers
\(q_k(w)\) need no continuity assumption, and the results do not identify
them with any particular adelic comparison character.
