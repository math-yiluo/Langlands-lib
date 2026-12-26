# Construction of the twisted induced operator

`twistedInduction` proves `TwistedInductionStatement`. Given compatible
coefficient data `CompatibleInductionTwist P σ ν θ ω U` for
\(\theta=\operatorname{Ad}(\delta)\) and a continuous unitary character
\(\omega\), it constructs a `TwistedAction` of the twisted space on the
normalized induced representation \(\pi\) = `P.normalizedInduction σ ν`.
Its operator at \(\delta\) is an isometry and acts on continuous compact
picture vectors by the formula of Waldspurger, *La formule des traces
locale tordue*, §2.5 (3), in the left translation convention explained in
`TwistedInduction`. The proof works with continuous compact picture
vectors and extends to the whole Hilbert space by density.

Write \(K\) for `R.maximalCompact`, \(S\) for `P.inducingSubgroup`,
\(M_0\) for `P.zeroLeviSubgroup` and \(\rho\) for `P.inducingRep σ ν`, the
normalized inducing action including the split exponent and the half
modulus. The automorphism \(\theta\) is `B.continuousAd hB δ`, whose
underlying map is `B.ad δ`.

## 1. Compact covariance

A function \(f\colon K\to H_\sigma\) is compactly covariant
(`IsCompactCovariant`) if \(f(km)=\sigma(m)^{-1}f(k)\) for
\(m\in K\cap M_0\). Every \(g\in G\) factors as \(g=ks\) with \(k\in K\),
\(s\in S\) (`exists_compact_mul_inducing`), and a covariant \(f\) extends to
\(F\) = `P.compactExtension σ ν f` on \(G\) with \(F(ks)=\rho(s)^{-1}f(k)\)
for every such factorization (`compactExtension_eq`). Hence
\(F(gs)=\rho(s)^{-1}F(g)\) (`compactExtension_mul`) and \(F|_K=f\)
(`compactExtension_apply_compact`).

The continuous covariant functions form a complex subspace \(C\) of
\(C(K,H_\sigma)\). For \(f\in C\) with extension \(F\) the proof defines on
\(G\)
\[
  T(g)=\omega(\theta^{-1}g)^{-1}\,U\bigl(F(\theta^{-1}g)\bigr),
  \qquad\text{that is}\qquad
  T(\theta x)=\omega(x)^{-1}U(F(x)).
\]
It is continuous because \(F\) is continuous (`continuous_compactExtension`)
and \(\omega\) is continuous with \(|\omega|=1\), so nowhere zero.

*Covariance of \(T\).* Let \(t\in S\). Since \(\theta\) carries \(S\) onto
itself (field `parabolic`), \(t=\theta(s)\) with \(s\in S\). The field
`intertwines` at the pair \(s^{-1},t^{-1}\) reads
\(\rho(t^{-1})U=\omega(s)^{-1}U\rho(s^{-1})\), so
\[
  T(\theta(x)\,t)=T(\theta(xs))=\omega(xs)^{-1}U\bigl(\rho(s^{-1})F(x)\bigr)
  =\omega(x)^{-1}\rho(t^{-1})U(F(x))=\rho(t^{-1})T(\theta x).
\]
The restriction \(f'=T|_K\) is continuous on \(K\). For \(m\in K\cap M_0\) the action
\(\rho(m)\) is \(\sigma(m)\) (`inducingRep_of_mem`), so the covariance of
\(T\) gives \(f'(km)=\sigma(m)^{-1}f'(k)\): the function \(f'\) is compactly
covariant. Writing any \(g\) as \(ks\) and comparing the covariance of \(T\)
with `compactExtension_eq` shows that \(T\) is the extension \(F'\) of
\(f'\). This is the formula of the statement,
\[
  F'(\theta g)=\omega(g)^{-1}U(F(g)),
\]
and since \(\theta\) carries \(K\) onto itself (field `compact`), on \(K\) it
reads \(f'(\theta k)=\omega(k)^{-1}U(f(k))\).

The transform \(f\mapsto f'\) is complex linear on \(C\): this is checked by
evaluating at \(\theta(k)\), since \(\theta\) restricts to a bijection of
\(K\). It is surjective: the inverse data \(\theta^{-1}\),
\(\chi(x)=\omega(\theta^{-1}x)^{-1}\) (again a continuous unitary character)
and \(U^{-1}\) satisfy `CompatibleInductionTwist`, and their transform is
inverse to \(f\mapsto f'\).

## 2. The Hilbert space extension

The restriction of \(\theta\) to \(K\) is an automorphism of the compact
topological group \(K\). The image of the normalized Haar measure of \(K\)
under it is a Haar probability measure, so equals the normalized Haar
measure (`Measure.isHaarMeasure_eq_of_isProbabilityMeasure`): the
automorphism preserves the measure.

Let \(e\colon C\to\pi\) send \(f\) to `P.compactPictureVector ν hf`, the
class of \(f\) in \(L^2(K,H_\sigma)\). Since \(U\) is an isometry and
\(|\omega|=1\), the pointwise norms satisfy \(\|f'(\theta k)\|=\|f(k)\|\).
Precomposition with the measure preserving automorphism preserves
\(L^2\) norms (`Lp.norm_compMeasurePreserving`), so
\(\|e(f')\|=\|e(f)\|\).

The image of \(e\) is dense in the induced space. It contains the
restrictions to \(K\) of the smooth vectors of the induced picture
(`normalizedInductionCompactRestriction`, covariant by
`apply_mul_of_mem_normalizedInductionSmooth`), whose classes are dense
(`denseRange_normalizedInductionEmbed`).

Mathlib's `LinearMap.extendOfIsometry` therefore extends
\(e(f)\mapsto e(f')\) to a linear isometry \(V\) of the induced space with
\(V(e(f))=e(f')\). The range of \(V\) is closed, since \(V\) is an isometry of
a complete space, and contains the dense set \(e(C)\) by surjectivity of
the transform. Hence \(V\) is surjective and is a linear isometric
equivalence (`LinearIsometryEquiv.ofSurjective`).

## 3. The intertwining relation

By `normalizedInductionRep_compactPictureVector`, \(\pi(g)\,e(f)\) is the
class of \(k\mapsto F(g^{-1}k)\) (`compactTranslate`). For \(f\in C\),
\(g\in G\) and \(l\in K\), the translate by \(\theta(g)\) of \(f'\) takes at
\(\theta(l)\) the value
\[
  F'\bigl(\theta(g)^{-1}\theta(l)\bigr)=F'(\theta(g^{-1}l))
  =\omega(g^{-1}l)^{-1}U\bigl(F(g^{-1}l)\bigr),
\]
and \(\omega(g)\) times the transform of the translate of \(f\) by \(g\)
takes the value \(\omega(g)\omega(l)^{-1}U(F(g^{-1}l))\). The two agree
because \(\omega(g^{-1}l)^{-1}=\omega(g)\omega(l)^{-1}\). Hence
\(\pi(\theta g)V=\omega(g)V\pi(g)\) on \(e(C)\). Both sides are continuous,
so the set where they agree is closed, and density gives
\[
  \pi(\theta g)\,V=\omega(g)\,V\,\pi(g)\qquad(g\in G)
\]
on the whole induced space.

## 4. The two twisted action identities

By the chart \(y\mapsto y\delta\) (`TwistedSpace.chart`) every point of the
twisted space is \(y\delta\) for a unique \(y\in G\), and the proof sets
\[
  \tilde\pi(y\delta)=\pi(y)\,V.
\]
Each \(\tilde\pi(\gamma)\) is invertible as a product of the invertible
operators \(\pi(y)\) and \(V\).

*Left identity.* By `TwistedSpace.mul_left`, \(g(y\delta)=(gy)\delta\), so
\[
  \tilde\pi(g\gamma)=\pi(gy)V=\pi(g)\pi(y)V=\pi(g)\tilde\pi(\gamma).
\]

*Right identity.* By `TwistedSpace.commute`, \((y\delta)g=y(\delta g)\), and
\(\delta g=\theta(g)\delta\) by the definition of `TwistedSpace.ad`. With
the intertwining relation of §3,
\[
  \tilde\pi(\gamma g)=\pi(y\,\theta(g))V=\pi(y)\pi(\theta g)V
  =\omega(g)\,\pi(y)V\pi(g)=\omega(g)\,\tilde\pi(\gamma)\pi(g).
\]

These are the fields `left` and `right` of `TwistedAction`. At
\(\gamma=\delta\), that is \(y=1\) (`TwistedSpace.one_left`), the operator
is \(V\). It is therefore an isometry, and it sends the compact picture
vector of each continuous covariant \(f\) to that of \(f'\), whose extension
satisfies \(F'(\theta g)=\omega(g)^{-1}U(F(g))\). This is the conclusion of
`TwistedInductionStatement`.
