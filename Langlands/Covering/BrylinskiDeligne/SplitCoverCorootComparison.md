# Simple-coroot comparison for a split covering group

Let \(G\) be a pinned split connected reductive group over an arbitrary field
\(k\), with maximal torus \(T\). Write \(C\to D\to G\) for the simply connected
cover of the derived group followed by its inclusion, and \(T_{\mathrm{sc}}\)
for the scheme-theoretic preimage of \(T\) in \(C\)
(`AlgebraicFundamentalGroup.Choice.scTorus` of `SplitPinning.derivedCoverChoice`).
The module takes a compatible based pinning
`q : SplitPinning.DerivedCoverPinning d π h` of \(C\) whose torus is identified
with \(T_{\mathrm{sc}}\). It uses the actual maps of rational points
`scInclusion` \(:T_{\mathrm{sc}}(k)\to C(k)\) and
`scToTorus` \(:T_{\mathrm{sc}}(k)\to T(k)\).

## The preimage torus

For a simple root \(\alpha\) write \(\alpha^\vee_{\mathrm{sc}}\) for its
coroot as a cocharacter of the torus of \(C\) and \(\alpha^\vee\) for its
coroot as a cocharacter of \(T\). `scCoroot q i` is the point
\(a\mapsto\alpha^\vee_{\mathrm{sc}}(a)\) of \(T_{\mathrm{sc}}(k)\).
`scInclusion_scCoroot` gives its image in \(C(k)\), the simple-coroot point
of the pinning of \(C\), and `scToTorus_scCoroot` shows that its image in
\(T(k)\) is \(\alpha^\vee(a)\), for the matching simple root of \(G\); this is
the coroot field `coroot_eq` of the based pinning. Since \(C\) is simply
connected, its simple coroots span its cocharacter lattice
(`SplitPinning.simpleCorootSpan_eq_top`), and `coordinates` is the resulting
isomorphism \(T_{\mathrm{sc}}(k)\cong\prod_{\alpha\in\Delta}k^\times\) of
`SplitPinning.simpleCorootCoordinates`. `coordinates_symm_mulSingle`
identifies the coordinate inclusions with the points
\(\alpha^\vee_{\mathrm{sc}}(a)\). In particular \(\alpha^\vee_{\mathrm{sc}}(a)\)
determines \(a\). The ambient point \(\alpha^\vee(a)\) need not determine
\(a\): for split \(\mathrm{PGL}_2\), \(\alpha^\vee(-1)=\alpha^\vee(1)\).

## Root extension input

Fix a Weyl-invariant quadratic form \(Q\) and a bisector datum \((D,\eta)\)
of \(Q\). `RootData` lists the hypotheses on a supplied extension \(R\) of
\(C(k)\) by Milnor \(K_2(k)\), with kernel inclusion \(i_R\):

- the kernel is central (`central`);
- `lift` gives an element \(h_\alpha(a)\) of \(R\) for each simple root
  \(\alpha\) and unit \(a\), lying over the image of
  \(\alpha^\vee_{\mathrm{sc}}(a)\) in \(C(k)\) (`lift_projects`), with
  \(h_\alpha(a)h_\alpha(b)=h_\alpha(ab)\,i_R(\{a,b\}^{Q(\alpha^\vee)})\)
  (`lift_mul`), the multiplication law of Brylinski–Deligne
  (11.1.4)–(11.1.5);
- `action` is an action of \(T(k)\) on \(R\) which lifts conjugation by
  \(T(k)\) after projection to \(G(k)\) (`action_projects`), fixes the kernel
  (`action_inl`), and multiplies \(h_\alpha(a)\) by
  \(i_R(\{\alpha(t),a\}^{Q(\alpha^\vee)})\) (`action_lift`, with this
  coefficient written `actionCoefficient`);
- for any \(s\in T_{\mathrm{sc}}(k)\) and any \(r\in R\) over the image of
  \(s\) in \(C(k)\), the image of \(s\) in \(T(k)\) acts as conjugation by
  \(r\) (`action_inner`).

## Comparison of the two restrictions

`rootRestriction R` and `torusRestriction δ` are the pullbacks of \(R\) and of
the bisector cover \(E_D\) of \(T(k)\) (`TorusK2Cover.groupExtension`) to
\(T_{\mathrm{sc}}(k)\). In them, `rootLift` pairs \(h_\alpha(a)\) with
\(\alpha^\vee_{\mathrm{sc}}(a)\in T_{\mathrm{sc}}(k)\), and `torusLift` pairs
the bisector lift `BisectorDatum.torusCorootLift`, the element
\((\{\eta(\alpha^\vee),a\},\alpha^\vee(a))\) of \(E_D\) over
\(\alpha^\vee(a)\in T(k)\), with the same point
\(\alpha^\vee_{\mathrm{sc}}(a)\). Both lifts are functions of the unit
\(a\), which is determined by the point \(\alpha^\vee_{\mathrm{sc}}(a)\).

`equiv` is an equivalence of extensions between the two restrictions over
the identities of \(K_2(k)\) and \(T_{\mathrm{sc}}(k)\), and
`equiv_apply_lift` shows that it sends each `rootLift` to the corresponding
`torusLift`. It is `ExtensionCoordinateComparison.equiv` for the coordinates
above, whose hypotheses are checked as follows.

- Same coordinate: both multiplication defects are
  \(\{a,b\}^{Q(\alpha^\vee)}\), by `lift_mul` and
  `BisectorDatum.torusCorootLift_mul`, using centrality of the kernels.
- Distinct coordinates: the commutator of the lifts at
  \(\alpha^\vee_{\mathrm{sc}}(a)\) and \(\beta^\vee_{\mathrm{sc}}(b)\) is
  \(\{\beta(t),b\}^{Q(\beta^\vee)}\) for \(t=\alpha^\vee(a)\in T(k)\) on both
  sides. In \(R\) this follows from
  `action_inner` and `action_lift`; in \(E_D\) it is
  `BisectorDatum.commutator_torusCorootLift`. The second coordinates commute
  in the commutative group \(T_{\mathrm{sc}}(k)\).

## Equivariance

`rootAction t` is the action of \(t\in T(k)\) on the root restriction: it
acts by `action` on the first coordinate and keeps the point of
\(T_{\mathrm{sc}}(k)\). That this is well defined, i.e. that the action
preserves the projection to \(C(k)\) on the restriction, is proved with
`ExtensionCoordinateComparison.hom_ext`: both homomorphisms agree on the
kernel and on the simple-coroot lifts. `restrictionComparison` is `equiv`
followed by the projection to \(E_D\). `restrictionComparison_action` states
equivariance: for \(e\in E_D\) over \(t\in T(k)\), `restrictionComparison`
intertwines `rootAction t` with conjugation by \(e\). The proof is a second
application of `ExtensionCoordinateComparison.hom_ext`. On the kernel both
sides agree by centrality. On a simple-coroot lift, both sides multiply the
bisector lift by \(\{\alpha(t),a\}^{Q(\alpha^\vee)}\), by
`rootAction_lift` and `BisectorDatum.commutator_torusCorootLift`.

## Assembly of the split cover

`assemblyData` provides the input `SplitCoverAssembly.Data` for the map
\(R\to C(k)\to G(k)\) and the inclusion \(T(k)\to G(k)\). Its comparison is
`restrictionComparison` composed with the inverse of
`SplitReductiveCoverAssembly.overlapEquiv`, which identifies the root
restriction with the inverse image of \(T(k)\) in \(R\). The projection
condition follows from the commutative square of the scheme-theoretic
preimage (`subgroupIntersection_condition`). The equivariance condition is
`restrictionComparison_action`, and the inner action condition is
`action_inner`.

`extension` is the extension of \(G(k)\) by \(K_2(k)\) given by
`SplitReductiveCoverAssembly.extension`, the antidiagonal quotient, and
`extension_central` shows that its kernel is central. `rootFactor_lift`
proves that the two images of a simple-coroot lift in the quotient agree:
the image of \(h_\alpha(a)\) from \(R\) equals the image of the bisector
lift from \(E_D\). `torusPullbackEquiv` recovers \(E_D\) as the pullback of
`extension` to \(T(k)\), and `rootPullbackEquiv` recovers \(R\) as its
pullback to \(C(k)\), both over the identities of the kernel and the base.
The second uses that `equiv` is the identity on the common kernel.

## Relation to the sources

The restriction diagram with the preimage torus \(T_{\mathrm{sc}}\) and the
comparison of the pulled back extensions are those of Gan–Gao, §2.5.
Their Proposition 2.5 states that the image in the cover of \(T\) of the
section \(s_\alpha\) at the point \(\alpha^\vee_{\mathrm{sc}}(a)\) of the
simply connected torus has point \(\alpha^\vee(a)\) and coefficient
\(\{\eta(\alpha^\vee),a\}\); in the coefficient-first order of the Lean
cover this is the pair \((\{\eta(\alpha^\vee),a\},\alpha^\vee(a))\) of
`torusLift`, placed over \(\alpha^\vee_{\mathrm{sc}}(a)\) in the pullback to
\(T_{\mathrm{sc}}(k)\). Gan–Gao characterize their comparison isomorphism by
its values on these elements attached to the simple coroots. Here the comparison is constructed on groups
of points from lifts that satisfy the hypotheses of `RootData`; these
hypotheses are not derived in this module from a construction of the root
extension. The multiplication law of
the lifts is Brylinski–Deligne (11.1.4)–(11.1.5), and the commutator in the
bisector cover is their Corollary 3.14. The quotient is the semidirect
product construction of Brylinski–Deligne, Construction 1.7, as used in
§6.7.

## Sources

- Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne
  extensions*, Astérisque 398 (2018), §2.5, printed pp. 198–199 (PDF
  pp. 216–217), and Proposition 2.5, printed p. 201 (PDF p. 219).
  `gan-gao-2018-langlands-weissman-program`, SHA-256
  `fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.
- Brylinski–Deligne, *Central extensions of reductive groups by \(K_2\)*,
  Construction 1.7 and §6.7, printed pp. 16–17 and 53 (PDF pp. 12–13 and
  49); Corollary 3.14, printed p. 33 (PDF p. 29); (11.1.4)–(11.1.7),
  printed pp. 73–74 (PDF pp. 69–70).
  `brylinski-deligne-2001-central-extensions`, SHA-256
  `24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
