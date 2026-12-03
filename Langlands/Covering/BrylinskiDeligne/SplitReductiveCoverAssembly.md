# The assembled extension on split reductive points

Let \(G\) be connected reductive over an arbitrary field \(k\), with a split maximal
torus \(i:T\hookrightarrow G\). Write \(C\) for the simply connected cover of
the derived group, \(q:C\to G\) for its composite map to \(G\), and
\(T_{\mathrm{sc}}=C\times_G T\) for the scheme-theoretic preimage torus.
`AlgebraicFundamentalGroup.Choice` supplies \(T\), \(C\), and their maps to
\(G\). Its `scTorus` is the preimage obtained from `subgroupIntersection`.

Let \(p:H\to C(k)\) and \(s:E\to T(k)\) be the projections of two group
extensions by a common group \(A\). Write \(\iota_H\) and \(\iota_E\) for
their coefficient inclusions. The action and comparison are the inputs of
`SplitCoverAssembly.Data` for \(f=q(k)\circ p\) and \(j=i(k)\). The torus
action on \(H\) lifts conjugation by \(j\). The comparison
\(f^{-1}(j(T(k)))\to E\) agrees over \(G(k)\) with \(f\), intertwines the
induced action of \(E\) on the overlap with conjugation in \(E\), and its
value at each overlap element acts by the corresponding inner automorphism
of \(H\).

`overlapEquiv` identifies the pullback of \(H\) along
\(T_{\mathrm{sc}}(k)\to C(k)\) with the subgroup \(f^{-1}(j(T(k)))\) of
\(H\). It sends \((h,t_{\mathrm{sc}})\) to \(h\). The commutativity of
the scheme pullback square places \(h\) in the overlap. For any \(h\) in
that subgroup, \(p(h)\) and its matching torus point lift to
\(T_{\mathrm{sc}}(k)\) by `subgroupIntersection_isPullback`. The first
projection of the scheme pullback is a closed immersion, so the second
coordinate is unique.

## Extension and restrictions

The antidiagonal quotient from `SplitCoverAssembly` maps a class
\([(h,e)]\) to \(q(k)(p(h))\,j(s(e))\).
In `exists_derived_mul_torus`, the split maximal torus is maximal split
by `IsMaximalTorus.isMaximalSplitTorus`. Its centralizer is represented by
\(T\) via `maximalTorusCentralizer`, so `simplyConnectedCentralizerProduct`
gives \(G(k)=q(k)(C(k))\,j(T(k))\). Surjectivity of \(p\) and \(s\) then
gives a class over each \(g\in G(k)\).

The map \(j\) is injective because \(i\) is a closed immersion.
`extension` uses the product and this injectivity in
`SplitCoverAssembly.Data.extension` to obtain the exact extension with
coefficient map \(b\mapsto [(1,\iota_E(b))]\).
`extension_central` gives centrality when \(\iota_E(A)\) is central in
\(E\). The action of \(E\) on \(H\) factors through \(T(k)\), so
\(\iota_E(A)\) acts trivially.

`torusPullbackEquiv` uses the abstract torus pullback equivalence. It
sends \(e\) to \(([(1,e)],s(e))\), commuting with the inclusion of \(A\)
and the projection to \(T(k)\).

`rootPullbackEquiv` sends \(h\) to \(([(h,1)],p(h))\) in the pullback
along \(q(k)\). On the overlap element corresponding to
\((\iota_H(b),1)\) in the pullback to \(T_{\mathrm{sc}}(k)\), the
comparison is required to take the value \(\iota_E(b)\). The overlap
relation then identifies \([(\iota_H(b),1)]\) with \([(1,\iota_E(b))]\).
The map commutes with the inclusion of \(A\) and the projection to \(C(k)\),
so `GroupExtension.Equiv.ofMonoidHom` gives the equivalence over the
identities of \(A\) and \(C(k)\).

## Relation to the sources

Brylinski–Deligne's Construction 1.7 quotients a semidirect product by the
antidiagonal of the common central coefficient group, and §6.7 uses this
construction with a torus complement and the derived group. Gan–Gao §2.5
gives the simply connected restriction square and its pullbacks with the
full preimage torus. The assembly on groups of points uses the
semidirect-product quotient with the full inverse image of that torus in
\(H\) as the overlap.

Kaletha–Prasad's Fact 2.6.22 gives the product with a Levi subgroup and
reduces to the minimal Levi subgroup that centralizes a maximal split
torus. The authors' corrections specify the Henselian valued-field and
perfect residue-field setting of the fact.
`simplyConnectedCentralizerProduct` supplies the minimal Levi case over
every field.

- Brylinski–Deligne, *Central extensions of reductive groups by \(K_2\)*,
  Construction 1.7 and §6.7, printed pp. 16–17 and 53 (PDF pp. 12–13 and
  49). `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
- Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
  §2.5, printed pp. 198–199 (PDF pp. 216–217).
  `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Fact 2.6.22,
  printed p. 104 (PDF p. 135). `kaletha-prasad-2023-bruhat-tits-new-approach`,
  SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Kaletha–Prasad, *Corrections and additions*, §2.6, insertion before
  Definition 2.6.20 (PDF p. 25). `kaletha-prasad-2024-corrections`,
  SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
