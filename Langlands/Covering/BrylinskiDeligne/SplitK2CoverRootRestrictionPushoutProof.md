# A pushed-out K₂ cover restricts to Kubota's cover on a root SL₂

The module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushoutProof`
proves the theorem
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.rootKubotaPushout`, whose
type is the proposition
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.RootKubotaPushoutStatement`
of the module
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionPushout`, for
all universe levels `u` (of the field), `v` (of the middle group \(E\)) and
`w` (of the coefficient group \(A\)). The field, the Steinberg symbol, the
groups, the root system and the quadratic form are arbitrary.

## The statement

Let `S : SteinbergTorusCover q M δ E` be a central extension of \(G(k)\) by
Milnor's \(K_2(k)\), `s : SteinbergSymbol k A` a Steinberg symbol with values
in a commutative group \(A\), and \(\alpha\) a root of the simply connected
cover \(C\) of the derived group. Write \(\kappa\) = `rootKubotaSymbol Q α`,
the symbol \((a, b) \mapsto \{a, b\}^{-Q(\alpha^\vee)}\) with values in
\(K_2(k)\), \(\kappa_s\) = `rootKubotaPushoutSymbol Q α s`, the symbol
\((a, b) \mapsto s(a, b)^{-Q(\alpha^\vee)}\) with values in \(A\), and
\(\lambda\) = `MilnorK2.lift s : K₂(k) →* A`, so that
\(\kappa_s = \lambda \circ \kappa\). The statement asserts a homomorphism
\(f\) from `KubotaCover` \(\kappa_s\) to the push-out
`SplitK2CoverPushout.Cover S s` of \(E\) along \(\lambda\) such that

1. `(SplitK2CoverPushout.extension S s).rightHom (f x)` is
   `rootSL2Hom q M α` of the projection of \(x\) to \(\mathrm{SL}_2(k)\);
2. \(f\) sends the central element `inl a` to
   `(SplitK2CoverPushout.extension S s).inl a`;
3. \(f\) sends the section at the upper unitriangular matrix
   `sl2Upper t` to `SplitK2CoverPushout.rootLift S s α t`;
4. \(f\) sends the section at the lower unitriangular matrix
   `sl2Lower t` to `SplitK2CoverPushout.rootLift S s (-α) t`, where
   \(-\alpha\) is `(chevalleySteinbergData CD .atLeastTwo).opposite α`.

## The proof

The module declares, besides the theorem, the following public declarations.

- `kubotaCoverDescent s f t hst φ ψ hψ hφ` (namespace
  `Langlands.Covering.BrylinskiDeligne`). Let \(s\) be a Steinberg symbol with
  values in \(A\), \(f : A \to B\) a homomorphism of commutative groups,
  \(t\) a Steinberg symbol with values in \(B\) such that
  \(t(a, b) = f(s(a, b))\) (`hst`), \(\varphi\) a homomorphism from
  `KubotaCover s` to a group \(H\) and \(\psi : B \to H\) a homomorphism
  whose values commute with every element of \(H\) (`hψ`), such that
  \(\varphi(\mathrm{inl}\, a) = \psi(f(a))\) for all \(a \in A\) (`hφ`). Then

  \[
  (b, g) \longmapsto \psi(b)\cdot \varphi(1, g)
  \]

  is a homomorphism from `KubotaCover t` to \(H\). An element \(x\) of
  `KubotaCover t` is the pair \((x_l, x_r)\) of its coordinates `x.left` in
  \(B\) and `x.right` in \(\mathrm{SL}_2(k)\), and \((1, g)\) is
  `sectionMap _ g`. The value at the unit is \(\psi(1)\varphi(1) = 1\). For the
  product, the action on the coefficients is trivial, so
  \((x y)_l = x_l\, y_l\, c_t(x_r, y_r)\) with Kubota's cocycle \(c_t\), and
  `kubotaFactor_map` with `hst` gives \(c_t(g, h) = f(c_s(g, h))\). In
  `KubotaCover s` the sections multiply as
  \((1, g)(1, h) = \mathrm{inl}(c_s(g, h))\,(1, gh)\) (`sectionMap_mul`), so
  \(\varphi(1, g)\varphi(1, h) = \psi(f(c_s(g, h)))\,\varphi(1, gh)\) by
  `hφ`. Moving \(\psi(y_l)\) past \(\varphi(1, x_r)\) by `hψ` then turns
  \(\psi(x_l)\varphi(1, x_r)\psi(y_l)\varphi(1, y_r)\) into
  \(\psi(x_l\, y_l\, f(c_s(x_r, y_r)))\,\varphi(1, x_r y_r)\), the value at
  \(xy\). The formula constructs the map from the coefficient push-out of
  `KubotaCover s` for any \(f\).
- `kubotaCoverDescent_apply`, `kubotaCoverDescent_inl` (the value at
  `inl b` is \(\psi(b)\), because `sectionMap _ 1` is the unit),
  `kubotaCoverDescent_sectionMap` (the value at `sectionMap _ g` is
  \(\varphi\) of `sectionMap _ g`, because \(\psi(1) = 1\)) and
  `kubotaCoverDescent_comp_kubotaCoverMap` (composed with
  `kubotaCoverMap s f t hst` the descent is \(\varphi\), by `hφ` and
  `inl_mul_sectionMap`).
- `SplitK2Cover.commute_extension_inl`: the image of \(A\) in
  `SplitK2CoverPushout.Cover S s` commutes with every element, from
  `SplitK2CoverPushout.central`.
- `SplitK2Cover.fromCover_comp_inl`: if \(f_0\) is a homomorphism from
  `KubotaCover κ` to \(E\) with \(f_0(\mathrm{inl}\, b)\) =
  `S.extension.inl b` for \(b \in K_2(k)\), then
  `SplitK2CoverPushout.fromCover S s` \(\circ f_0\) sends `inl b` to
  `(SplitK2CoverPushout.extension S s).inl (MilnorK2.lift s b)`, by
  `SplitK2CoverPushout.fromCover_inl`.
- `SplitK2Cover.rootKubotaPushoutHom S s α f₀ hf₀`: the descent
  `kubotaCoverDescent` with \(s = \kappa\), \(f = \lambda\),
  \(t = \kappa_s\) (the identity `hst` holds by definition of
  `rootKubotaPushoutSymbol` through `MooreSymbol.symbolMap`),
  \(\varphi\) = `fromCover S s` \(\circ f_0\) and
  \(\psi\) = `(SplitK2CoverPushout.extension S s).inl`. Explicitly
  \(x \mapsto \mathrm{inl}(x_l)\cdot\) `fromCover S s` \((f_0(1, x_r))\)
  (`rootKubotaPushoutHom_apply`). It is the identity on \(A\)
  (`rootKubotaPushoutHom_inl`) and sends `sectionMap _ g` to
  `fromCover S s (f₀ (sectionMap _ g))` (`rootKubotaPushoutHom_sectionMap`).
- `SplitK2Cover.rightHom_rootKubotaPushoutHom`: if \(f_0\) lies over
  `rootSL2Hom q M α`, so does `rootKubotaPushoutHom`. Indeed the image of
  `inl` in \(G(k)\) is trivial (`rightHom_inl`), `fromCover S s` lies over
  \(G(k)\) (`SplitK2CoverPushout.rightHom_fromCover`), and the projection of
  \((1, x_r)\) is \(x_r\), the projection of \(x\).
- `SplitK2Cover.rootKubotaPushout_of_hom`: from a homomorphism \(f_0\) from
  `KubotaCover κ` to \(E\) with the four properties of
  `RootKubotaRestrictionStatement` (over `rootSL2Hom q M α`, the identity on
  \(K_2(k)\), and the sections at `sl2Upper t` and `sl2Lower t` going to
  `S.rootLift α t` and `S.rootLift (-α) t`), the homomorphism
  `rootKubotaPushoutHom S s α f₀ hf₀` has the four properties of
  `RootKubotaPushoutStatement`. The first two are the previous lemmas. For the
  last two, `rootKubotaPushoutHom_sectionMap` and the properties of \(f_0\)
  give `fromCover S s (S.rootLift β t)` for \(\beta = \alpha\) and
  \(\beta = -\alpha\), which is `SplitK2CoverPushout.rootLift S s β t` by
  definition (`SplitK2CoverPushout.steinbergLift` is `fromCover S s`
  composed with `S.steinbergHom`, and `S.rootLift β t` is `S.steinbergHom`
  of the root generator).

The theorem `rootKubotaPushout` takes, for given data, the homomorphism
\(f_0\) and its four properties from
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.rootKubotaRestriction`,
which proves `RootKubotaRestrictionStatement` in
`Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootRestrictionProof`.
It then applies `rootKubotaPushout_of_hom`.

## Sources

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
K₂*, Publ. Math. IHÉS 94 (2001), 5–85, source ID
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`, §11.1,
printed pp. 72–73 (PDF pp. 68–69): for \(\mathrm{SL}_2\), Steinberg's cocycle
of the extension by \(K_2\) attached to \(Q\) is (11.1.4), and (11.1.5) gives
\(c(\alpha^\vee_+(a), \alpha^\vee_+(b)) = Q(\alpha^\vee_+)\{a, b\}\) (written
additively in \(K_2\)); §11.2, printed pp. 74–75 (PDF pp. 70–71), applies this
to the \(\mathrm{SL}_2\) of each root. The present proof pushes the resulting
identification of the restriction with Kubota's cover out along the
homomorphism \(K_2(k) \to A\) induced by \(s\). The map on the coefficient
push-out is constructed by `kubotaCoverDescent`.

T. Kubota, *Topological covering of SL(2) over a local field*, J. Math. Soc.
Japan 19 (1967), 114–121, source ID `kubota-1967-topological-covering-sl2`,
SHA-256 `05a9e91bc8a2a7030163941d3cc5d1709c95979bcf08def60aec0e1019e0f92c`,
formula (2), printed p. 114 (PDF p. 1): Kubota's factor set
\(a(\sigma, \tau) = (x(\sigma), x(\tau))(-x(\sigma)^{-1}x(\tau), x(\sigma\tau))\),
which `KubotaCover` uses for an arbitrary Steinberg symbol.
