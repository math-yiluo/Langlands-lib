# A rational point of a torus whose image under an embedding has a strongly regular power

This module proves `Langlands.Stabilization.Elliptic.exists_rationalPoint_pow_stronglyRegular`, together with the helper `TwistedTorusRegularPoint.surjective_multiplication`. It supplies the regular rational point in the proof of `TwistedTorusTransferStatement` (module `Langlands.Stabilization.Elliptic.TwistedTorusTransferProof`).

$F$ is a field of characteristic zero and $\bar F$ is `AlgebraicClosure F`. A subscript $\bar F$ denotes base change along `algebraBaseMap F (AlgebraicClosure F)`.

## `surjective_multiplication`

For a torus $T$ over $F$ and an integer $m > 0$, multiplication by $m$ on $T_{\bar F}$ (`multiplication … (m : ℤ)`) is surjective on underlying spaces.

Proof. $T_{\bar F}$ is split (`isSplitTorus_baseChange_algebraicClosure`, module `Langlands.Stabilization.Elliptic.InnerRealizationDualProof`). `IsSplitTorus.realizeCocharacterSublattice` (module `Langlands.GroupScheme.Torus.CocharacterSublattice`), applied to the full cocharacter lattice $L = X_*(T_{\bar F})$ (the submodule `⊤`, for which the required inclusion $m X_*(T_{\bar F}) \subseteq L$ holds trivially), gives a split torus with two isogenies to and from $T_{\bar F}$ whose composite on $T_{\bar F}$ is multiplication by $m$ (`reverse_hom`). Isogenies are surjective, and so is their composite.

## `exists_rationalPoint_pow_stronglyRegular`

Let $G$ be a connected reductive group over $F$, $j : A \to G$ a maximal torus, $T$ a torus over $F$, $f : T_{\bar F} \to A_{\bar F}$ an isomorphism over $\bar F$, and $m > 0$. Then there is $t \in T(F)$ with the following property. Let $y = j(f(t))$, as a point of $G_{\bar F}$ over $\bar F$. Every point $c$ of $G_{\bar F}$ over a test object $Z$ over $\bar F$ that commutes with the restriction of $y^m$ to $Z$ factors through $j_{\bar F}$. That is, the all-test centralizer of $y^m$ lies in $A_{\bar F}$.

Proof.

1. $j_{\bar F}$ is a maximal torus of $G_{\bar F}$ (`maximalTorusBaseChange`, module `Langlands.GroupScheme.Torus.MaximalBaseChangeProof`). By `algClosedStronglyRegularTorusPoint` (module `Langlands.GroupScheme.Absolute.StronglyRegularTorusPointProof`) there is a nonempty open subset $U$ of $A_{\bar F}$ such that every point $v$ of $A_{\bar F}$ over $\bar F$ with image in $U$ has its all-test centralizer in $G_{\bar F}$ contained in $A_{\bar F}$.
2. Let $W \subseteq T_{\bar F}$ be the preimage of $U$ under $f \circ [m]$, where $[m]$ is multiplication by $m$. It is open. It is nonempty: for $u \in U$, the point $f^{-1}(u)$ has a preimage under $[m]$ by `surjective_multiplication`.
3. The rational points of $T$ are dense in $T_{\bar F}$. $T$ has dense rational points by `IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting` (module `Langlands.GroupScheme.Rational.TorusGeneratedEnvelopeDensity`) with `torusFiniteGaloisSplitting`, and `dense_geometricRationalPointHom` (module `Langlands.GroupScheme.Rational.GeometricPointHom`) passes this to $T_{\bar F}$. So the image of some $t \in T(F)$ lies in $W$.
4. Let $v = f([m](t_{\bar F}))$, a point of $A_{\bar F}$ over $\bar F$. The spectrum of $\bar F$ has one point, which $v$ maps into $U$. So step 1 applies to $v$. Its image $j_{\bar F}(v)$ is $y^m$, because $[m](t_{\bar F}) = t_{\bar F}^m$ (`points_multiplication`) and $j_{\bar F} \circ f$ is a homomorphism.

## Relation to the sources

This is the choice of a regular element in the proof of Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), Lemma 2.1, printed p. 787: rational points of the twisted torus are Zariski dense, and the regular elements form a nonempty open subset. The version here asks that the $m$-th power be strongly regular. This is the form needed after passing to the derived group in `Langlands.Stabilization.Elliptic.TwistedTorusTransferProof`.
