# Monodromy of a pullback along a map of fields

Let \(\varphi\colon K\to L\) be a homomorphism of fields, \(\Omega\) and
\(\Omega_L\) separable closures of \(K\) and \(L\), and
\(\iota\colon\Omega\to\Omega_L\) a ring homomorphism extending \(\varphi\),
that is \(\iota(x)=\varphi(x)\) for \(x\in K\) (hypothesis `hι`). The module
`Langlands.Correspondence.Laumon.FieldMonodromyPullback` compares the geometric
stalk of an arithmetic lisse \(\overline{\mathbf Q}_\ell\)-sheaf \(G\) on
\(\operatorname{Spec}K\) with the geometric stalk of its inverse image along
\(\operatorname{Spec}\varphi\colon\operatorname{Spec}L\to\operatorname{Spec}K\).
It generalizes [`FieldMonodromyBaseChange`](FieldMonodromyBaseChange.md), which
treats \(\varphi=\) `algebraMap K L` and a \(K\)-embedding \(\iota\), to an
arbitrary homomorphism of fields. Field automorphisms are the case used here.

## Origin

Inverse image along \(\operatorname{Spec}L\to\operatorname{Spec}K\)
corresponds, on the stalks at geometric points over \(\Omega\) and
\(\Omega_L\), to restriction of Galois modules along the map
\(\operatorname{Gal}(\Omega_L/L)\to\operatorname{Gal}(\Omega/K)\) defined by
\(\iota\). This is the fibre description of lisse sheaves on the spectrum of a
field in Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987),
(2.1.2)–(2.1.2.1), printed p. 152. Laumon introduces the reflection
\(a\colon\pi\mapsto-\pi\) of a henselian trait immediately before Théorème
(2.4.3), p. 163, and uses its pullback in the quasi-inverse
\(a^*\mathcal F(-)(1)\) of (2.4.3)(i)c), p. 163, and in the composition
isomorphism (2.5.6), p. 169. For an automorphism \(\varphi\) of \(K\) and an extension \(\rho\)
of \(\varphi\) to \(\Omega\), the formula expressing the monodromy of
\(\varphi^*G\) as the monodromy of \(G\) transported by conjugation with
\(\rho\) follows from the functorial stalk comparison above. It is derived in
this module.

## Declarations

In the namespace `Langlands.Henniart.Laumon`, with
`s_K = fieldGeometricPoint K Ω`, `s_L = fieldGeometricPoint L ΩL` and
`f = Spec.map (CommRingCat.ofHom φ)`:

- `fieldMonodromyPullback φ ι hι G` is a \(\overline{\mathbf Q}_\ell\)-linear
  isomorphism from the stalk of `G` at `s_K` to the stalk of
  `G.upperStar l f` at `s_L`.
- `fieldMonodromyPullback_commutes` states that, for
  \(\sigma\in\operatorname{Gal}(\Omega/K)\) and
  \(\tau\in\operatorname{Gal}(\Omega_L/L)\) with
  \(\iota\circ\sigma=\tau\circ\iota\), the isomorphism carries
  `fieldMonodromy l K Ω G σ` to `fieldMonodromy l L ΩL (G.upperStar l f) τ`.
- `fieldMonodromyPullback_naturality` states that the isomorphism is natural
  in `G`. For a morphism \(a\colon G\to H\) it carries the stalk map
  `lisseStalkMap l K Ω a` to the stalk map of the inverse image
  `(f)^*ᵃ[l].map a.hom`.
- `fieldMonodromyAutPullbackEquiv φ ρ hρ G` handles an automorphism `φ : K ≃+* K`
  and an automorphism `ρ : Ω ≃+* Ω` extending it. It is an equivalence of
  representations of \(\operatorname{Gal}(\Omega/K)\) from the monodromy of
  `G`, restricted along the inverse of `semilinearAutCongr φ ρ hρ`
  (\(\sigma\mapsto\rho^{-1}\sigma\rho\), module
  `Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport`), to the
  monodromy of the inverse image of `G` along `Spec φ`.
  `fieldMonodromyAutPullbackEquiv_apply` states that its underlying map is
  `fieldMonodromyPullback`.

## Proofs

The proofs follow those of `FieldMonodromyBaseChange`. The private helpers of
that module are restated here under new names, since private declarations
cannot be imported. The map \(\iota\) extends to the algebraic closures by
`IsAlgClosed.lift`. Write \(\tilde\iota\) for this extension. The square of
geometric points `specExtend_point` commutes because
\(\iota\circ\mathrm{algebraMap}=\mathrm{algebraMap}\circ\varphi\). The stalk
isomorphism is restriction of sections along \(\operatorname{Spec}\tilde\iota\),
an isomorphism of stalks through the universal covers (`isIso_ptRes_app`,
`isIso_liftRes_app`), followed by the composition isomorphism
`upperStarStalkIso`.

For the Galois actions, `LisseMonodromy.mono_galoisToAut_hom_app` (module
`FieldMonodromyBaseChange`) writes the action of an automorphism as
restriction along its map of spectra. The extension \(\tilde\iota\) satisfies
\(\tilde\iota\circ\tilde\sigma=\tilde\tau\circ\tilde\iota\) on the algebraic
closures, because \(\overline\Omega\) is purely inseparable over \(\Omega\)
(`IsPurelyInseparable.injective_comp_algebraMap`). The square of sections then
commutes by functoriality of restriction (`resOver_comp`, `resOver_congr`) and
its compatibility with `upperStarComp`.

Naturality combines the naturality of the restriction `resOver` with
`upperStarStalkIso_hom_naturality`.

For an automorphism, \(h\in\operatorname{Gal}(\Omega/K)\) acts on the pullback
and \(\sigma=\rho^{-1}h\rho\) acts on `G`. These satisfy
\(\rho\circ\sigma=h\circ\rho\), which is the hypothesis of
`fieldMonodromyPullback_commutes`.
