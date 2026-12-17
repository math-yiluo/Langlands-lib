# Correcting the simple-root values

The theorem `simpleRootKernelPaths` proves
`SimpleRootKernelPathsStatement`. Let \(T\subset G\) be the torus of the
split pinning, \(S\) the given set of simple roots and \(F\) the subgroup
functor, which contains the image in \(G\) of every cocharacter of \(T\)
pairing to zero with \(S\). Starting from \(t\in T(k)\) with image in
\(F(k)\) and \(\alpha(t)=1\) for \(\alpha\in S\), the proof makes the
values of the remaining simple roots equal to one by multiplying with
points of suitable cocharacters.

## Induction on the corrected simple roots

The private lemma `correct_simple_values` uses induction on a finite set
\(s\) of simple roots. It produces \(t'\in T(k)\) whose image lies in
\(F(k)\), whose image is joined to that of \(t\) by
`SubgroupFunctor.JoinedByFamilies`, and with \(\beta(t')=1\) for every
simple root \(\beta\) in \(S\) or in \(s\). The empty set is handled by
\(t\) itself. A new root \(a\in S\) needs no change.

For a new simple root \(a\notin S\), the simple roots are linearly
independent over \(\mathbb Q\) (`SplitPinning.linearIndependent_toRat_simpleRoot`).
Thus `IsSplitTorus.exists_scaled_pairings` gives an integer \(d>0\) and a
cocharacter \(\nu\) with \(\langle a,\nu\rangle=d\) and
\(\langle b,\nu\rangle=0\) for every other simple root \(b\). In particular
\(\nu\) pairs to zero with \(S\), so its image \(q\) in \(G\) lies in
\(F(\mathbb G_m)\). Since \(k\) is algebraically closed, there is
\(y\in k^\times\) with \(y^d=a(r)^{-1}\), where \(r\) is the current point
(`gmPoint_zpow_surjective`). The new point is \(r\,\nu(y)\). By
`eval_cocharacter`, \(\beta(\nu(y))=y^{\langle\beta,\nu\rangle}\). Hence
\(a(r\,\nu(y))=1\), and the values of the other simple roots do not change.

## The connected family

The lemma `joined_mul_of_cocharacter` gives the new link of the chain. Let
\(x\in F(k)\) and let \(q\colon\mathbb G_m\to G\) lie in \(F\). The family
over \(\mathbb G_m\) given by \(x\) pulled back to \(\mathbb G_m\) times
\(q\) lies in \(F(\mathbb G_m)\). The scheme \(\mathbb G_m\) is connected
(`isSplitTorus_gm.connectedSpace`). The family specializes to \(x\) at
\(1\) and to \(x\,q(y)\) at \(y\). This is
`SubgroupFunctor.InConnectedFamily`. Since `JoinedByFamilies` is the
reflexive–transitive closure of this relation, `Relation.ReflTransGen.tail`
adds the link to the chain.

## Reaching the centre

Applying the induction to all simple roots gives a point \(t'\) on which
every simple root is trivial. The private lemma `central_of_simple_one`
shows that the image of \(t'\) is central. Evaluation at \(t'\) is a
homomorphism from the character group of \(T\) to \(k^\times\)
(`characterLattice.pointCharacters`). It kills the simple roots, hence
their integral span, and every root of the root datum lies in that span
(`RootPairing.Base.root_mem_span_int`). The roots of the root datum are
exactly the roots of \(G\) relative to \(T\) (`SplitPinning.isRootDatum`).
So every root of \(G\) is trivial on \(t'\), and `splitRootKernelCenter`
identifies the image of \(t'\) as a point of the scheme-theoretic centre
of \(G\).
