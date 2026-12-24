# Proof of factorization at the finite places

The theorem `phaseFactorization` proves the [finite product formula](PhaseFactorization.md).
Write \(X=\mathbb A_{k,f}\) and \(X_T\) for its closed subgroup of
adeles vanishing at all places in the finite set \(T\). Write \(q_T\)
for the restriction of the [finite half phase](FinitePhase.md) to this
subgroup.

First consider a continuous additive inclusion \(i:Y\to X\) with a
continuous retraction \(p\), and suppose the bicharacter \(B\) of the
phase on \(X\) satisfies \(B(ipx,iy)=B(x,iy)\). Compact open subgroups
pull back under \(i\) to compact open subgroups. Indeed, the preimage is
closed and contained in the compact image under \(p\). This gives compact
open exhaustion on \(Y\) by applying exhaustion on \(X\) to images of
compact sets and preimages of neighborhoods. The two annihilator bounds
for self-duality on \(Y\) follow by projecting the compact sets in the
corresponding bounds on \(X\) by \(p\). Thus the restricted phase is of
second degree.

Apply this argument to a single place by coordinate evaluation and to
\(X_T\) by setting the coordinates in \(T\) to zero. The orthogonality
identity follows in each case from \(B(x,y)=\psi_f(xy)\). For \(v\notin T\)
addition gives a topological additive isomorphism
\(k_v\times X_{T\cup\{v\}}\simeq X_T\). The two summands have disjoint
support, so the phase is a product. Invariance under isomorphism and
multiplicativity of the [Weil index](../../Theta/WeilIndex/Defs.md) now
give, by induction,
\[
 \gamma(q_f)=\left(\prod_{v\in T}\gamma(q_v)\right)\gamma(q_T).
\]

Choose a lattice \(L_m\) on which \(q_f=1\), using local constancy at
zero. Its [annihilator](../../Global/RankinSelberg/SchwartzBruhatProof/Duality.md)
is \(L_n\) with \(n=n_\psi-m\). Let \(S\) contain the supports of both
\(m\) and \(n\). For \(T\supseteq S\), the lattice \(L_m\cap X_T\) is
self-dual in \(X_T\). Indeed, any annihilator element in \(X_T\) pairs
trivially with all of \(L_m\), since setting the coordinates in \(T\) to
zero preserves \(L_m\) and the pairing. It therefore belongs to
\(L_n\cap X_T=L_m\cap X_T\). The reverse inclusion follows from
triviality of the phase. The self-dual lattice criterion gives
\(\gamma(q_T)=1\). Splitting off any one place outside \(S\) from
\(X_S\) then gives its individual index equal to one as well.
