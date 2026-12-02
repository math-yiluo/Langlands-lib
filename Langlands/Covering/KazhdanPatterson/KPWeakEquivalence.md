# Weak equivalence of genuine representations of covers of GL_r

This module formalizes Definition 4.2 of Kaplan, Lapid and Zou
(printed p. 1063, PDF p. 23). Two irreducible genuine representations
of a cover are *weakly equivalent* when one is isomorphic to the twist
of the other by \(\chi\circ\det\circ\mathrm{pr}\) for a character
\(\chi\) of \(F^\times\) with \(\chi^n=1\). The module defines this
twist as a functor on genuine smooth representations, the relation, and
the set of weak equivalence classes of irreducible genuine
representations, which Kaplan, Lapid and Zou denote
\(\mathrm{Irr}_{\epsilon,\sim}(G_\beta)\). It proves that the relation
is an equivalence relation that contains isomorphism.

Everything is stated for an arbitrary topological group `G` with a
coefficient map `ι : A →* G` and a continuous homomorphism
`p : G →* GL_r(F)` that is trivial on the coefficients. Two instances
are needed by Kaplan, Lapid and Zou: the cover of a standard Levi
subgroup (with the projection `kpLeviProjection B σ` defined here) and
the whole cover (with the Library's `projection σ`).

## Setting

Throughout:

- `A` is a commutative group, `G` a group with a topology (no
  compatibility between the group structure and the topology is
  assumed), `r : ℕ`, and `ι : A →* G` a homomorphism (the inclusion of
  the coefficients).
- `F` is a field. From the declaration
  `isOpen_ker_kpDeterminantCharacter` on, `F` also carries
  `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`,
  so it is a nonarchimedean local field, and `GeneralLinear r F` has the
  Library's topology.
- `p : G →* GeneralLinear r F` is a homomorphism (the projection to
  \(\mathrm{GL}_r(F)\)), `hp : Continuous p`, and
  `hpι : ∀ a, p (ι a) = 1`.
- `n : ℕ` with `hn : (n : F) ≠ 0`. The hypothesis `hn` is used only to
  show that the kernel of the twisting character is open.
- `ε : FaithfulCoefficientCharacter A` is an injective homomorphism
  `A →* ℂˣ`. `GenuineSmoothRep ι ε` (module `GenuineSmooth`) is the
  full subcategory of smooth complex representations of `G`, with
  carriers in a universe `uV`, on which each `ι a` acts by the scalar
  `ε a`.

## Declarations

### Twisting genuine representations

- `GenuineSmoothRep.twistFunctor ι ε χ hχ hχι`, for a character
  `χ : G →* ℂˣ` with open kernel (`hχ`) and `χ (ι a) = 1` for all `a`
  (`hχι`): the endofunctor of `GenuineSmoothRep ι ε` that restricts the
  Library's `SmoothRep.twistFunctor χ hχ` (module
  `Langlands.Representation.Category.Twist`). Since `χ` is trivial on
  the image of `ι`, the twisted representation is again genuine.
  `GenuineSmoothRep.twistFunctor_obj_representation` (proved by `rfl`)
  says that the twisted action is `Langlands.twist χ π`, that is
  \(g\mapsto\chi(g)\,\pi(g)\) on the same carrier. Morphisms are not
  changed.

### The determinant character

- `kpDeterminantCharacter p χ`, for `χ : Fˣ →* ℂˣ`: the character
  \(g\mapsto\chi(\det(p\,g))\) of `G`
  (`kpDeterminantCharacter_apply`, by `rfl`).
- `kpDeterminantCharacter_coefficient ι p hpι χ`: it is trivial on the
  image of `ι`.
- `comap_determinantPowerSubgroup_le_ker_kpDeterminantCharacter p n χ hχ`:
  if `χ x ^ n = 1` for all `x`, the kernel contains the inverse image
  under `p` of the Library's `determinantPowerSubgroup n r F` (module
  `DeterminantPowerProduct`), the matrices whose determinant is an
  \(n\)-th power, since \(\chi(a^n)=\chi(a)^n=1\).
- `isOpen_ker_kpDeterminantCharacter p hp n hn χ hχ`: under the same
  hypothesis the kernel is open in `G`. It is the inverse image under
  the continuous map `p` of the kernel of \(\chi\circ\det\) on
  \(\mathrm{GL}_r(F)\). That kernel contains the Library's open
  subgroup `determinantPowerOpenSubgroup n hn r` (module
  `LocalPowerIndex`), so it is open (`Subgroup.isOpen_of_openSubgroup`
  in the topological group \(\mathrm{GL}_r(F)\)).

### The twist, weak equivalence and the classes

- `kpDeterminantTwist ι p hp hpι n hn ε χ hχ`, for `χ : Fˣ →* ℂˣ` and
  `hχ : ∀ x, χ x ^ n = 1`: the functor \(\pi\mapsto\pi\chi\) on
  `GenuineSmoothRep ι ε`, namely `GenuineSmoothRep.twistFunctor` for
  `kpDeterminantCharacter p χ`.
  `kpDeterminantTwist_obj_representation` (by `rfl`) gives its action
  as `Langlands.twist (kpDeterminantCharacter p χ) π`.
- `IsKPWeaklyEquivalent ι p hp hpι n hn ε π π'`: there are
  `χ : Fˣ →* ℂˣ` and `hχ : ∀ x, χ x ^ n = 1` and an isomorphism
  `(kpDeterminantTwist ι p hp hpι n hn ε χ hχ).obj π ≅ π'` in the
  genuine category. Since the genuine category is a full subcategory,
  this is an isomorphism of smooth representations \(\pi\chi\cong\pi'\).
  The relation is defined on all genuine smooth representations, not
  only on irreducible ones.
- `isKPWeaklyEquivalent_of_iso`: isomorphic representations are weakly
  equivalent (take \(\chi=1\); the twist by the trivial character is
  the same action).
- `isKPWeaklyEquivalent_equivalence`: the relation is an equivalence
  relation. For symmetry the proof uses \(\chi^{-1}\) and the equality
  of actions \((\pi\chi)\chi^{-1}=\pi\); for transitivity it uses
  \(\eta\chi\) and \(\pi(\eta\chi)=(\pi\chi)\eta\). Each equality of
  actions on one carrier becomes an isomorphism through the Library's
  `equivOfRepresentationEq` and `SmoothRep.mkIso`.
- `KPIrreducibleGenuineRep ι ε`: the type of genuine smooth
  representations whose underlying smooth representation is irreducible
  (`SmoothRep.IsIrreducible`).
- `kpWeakEquivalenceSetoid ι p hp hpι n hn ε`: weak equivalence as a
  setoid on `KPIrreducibleGenuineRep ι ε`.
- `KPIrrTwistClass ι p hp hpι n hn ε`: the quotient of
  `KPIrreducibleGenuineRep ι ε` by this setoid.

### The two instances

Let `B : BlockShape r` be a composition \(\beta=(r_1,\dots,r_k)\) of
\(r\) and `σ : CentralTwoCocycle (GeneralLinear r F) A` a central
cocycle, with extension `σ.Extension` and projection `projection σ`.
Let `D : LocalSplitData (projection σ)` (module `LocalSplitTopology`) be
a local splitting of the projection over an open subgroup, and give
`σ.Extension` its group topology `D.topology`.

- The covered standard Levi. `leviPreimage B σ` (module
  `LeviCoverComparison`) is the preimage in `σ.Extension` of the
  block-diagonal Levi subgroup
  \(M_\beta\cong\mathrm{GL}_{r_1}(F)\times\dots\times\mathrm{GL}_{r_k}(F)\),
  with the subspace topology, and
  `leviPreimageCoefficientInclusion B σ` (module
  `CoveredLeviCentralExtension`) is the inclusion of the coefficients.
  This module defines `kpLeviProjection B σ`, the composite of the
  inclusion of `leviPreimage B σ` in `σ.Extension` with
  `projection σ` (`kpLeviProjection_apply`, by `rfl`), and proves
  `kpLeviProjection_coefficient B σ` (it is trivial on the
  coefficients) and `continuous_kpLeviProjection B σ D` (it is
  continuous for `D.topology`, from the Library's
  `LocalSplitData.continuous_projection`). So the declarations above
  apply with `ι := leviPreimageCoefficientInclusion B σ`,
  `p := kpLeviProjection B σ`, `hp := continuous_kpLeviProjection B σ D`
  and `hpι := kpLeviProjection_coefficient B σ`.
- The whole cover. The declarations apply with
  `ι := NormalizedTwoCocycle.Extension.inl σ`, `p := projection σ`,
  `hp := D.continuous_projection` and
  `hpι := NormalizedTwoCocycle.Extension.projection_inl σ`, all from
  the Library. This is the case \(\beta=(r)\).

The module defines no abbreviations for these two instances; the
arguments listed above are passed explicitly.

## Comparison with Kaplan, Lapid and Zou

Kaplan, Lapid and Zou fix \(n\ge1\) and assume that
\(\mu_n=\mu_n(F)\) has order \(n\), so the characteristic of \(F\)
does not divide \(n\). They let \(X_n(F^\times)\) be the finite group
of characters \(\chi\) of \(F^\times\) with \(\chi^n=1\), that is, the
characters that factor through \(F^\times/F^{\times n}\), where
\(F^{\times n}\) is an open subgroup of finite index (§4, printed
p. 1061, PDF p. 21). On printed p. 1063 (PDF p. 23) they fix a faithful
character \(\epsilon\) of \(\mu_n\), call a representation of a
subgroup \(H\supseteq\mu_n\) of their cover \(G_r\) genuine when
\(\mu_n\) acts by \(\epsilon\), and write \(\pi\chi\) for the twist of
\(\pi\) by the pullback of \(\chi\) to \(H\) via
\(\det\circ\mathrm{pr}\). Definition 4.2 calls
\(\pi,\pi'\in\mathrm{Irr}_\epsilon(G_\beta)\) weakly equivalent if they
lie in the same \(X_n(F^\times)\)-orbit under twisting, and lets
\(\mathrm{Irr}_{\epsilon,\sim}(G_\beta)\) be the set of these orbits.
Here \(G_\beta\) is the preimage of the standard Levi subgroup
\(M_\beta\); for \(\beta=(r)\) it is the whole cover \(G_r\). Kaplan,
Lapid and Zou use the classes on both kinds of groups: for instance,
in the paragraph following Remark 4.9 (printed p. 1066, PDF p. 26)
they obtain, from their Proposition 3.19 and Remark 4.4, a bijection
\(\mathrm{Irr}_{\epsilon,\sim}(G_{r_1})\times\dots\times
\mathrm{Irr}_{\epsilon,\sim}(G_{r_k})\to
\mathrm{Irr}_{\epsilon,\sim}(G_\beta)\), whose source involves the
whole covers \(G_{r_i}\) of \(\mathrm{GL}_{r_i}(F)\). (Remark 4.9
itself treats the single-block case \(\beta=(r)\).)

The correspondence is as follows.

- The groups. Kaplan, Lapid and Zou's \(G_\beta\), with the inclusion
  of \(\mu_n\) and \(\mathrm{pr}\), is the instance of the covered Levi
  above; \(G_r\) is the instance of the whole cover.
- The characters. `IsKPWeaklyEquivalent` quantifies over all group
  homomorphisms `χ : Fˣ →* ℂˣ` with `χ x ^ n = 1` for every `x`, with
  no continuity condition. Such a homomorphism is trivial on
  \(F^{\times n}\), which is open (the Library's open subgroup
  `localFieldUnitPowers n hn`, module `LocalPowerIndex`), so it is
  locally constant. So these are exactly the elements of
  \(X_n(F^\times)\). This identification is a remark and is not stated
  in Lean; the module uses the openness of \(F^{\times n}\) only through
  `determinantPowerOpenSubgroup`, to prove that the kernel of
  \(\chi\circ\det\circ p\) is open.
- The orbits. The twist acts on isomorphism classes, and the equality
  \(\pi(\eta\chi)=(\pi\chi)\eta\) of actions makes this an action of
  the group \(X_n(F^\times)\). Two classes lie in the same orbit exactly
  when \(\pi\chi\cong\pi'\) for some \(\chi\in X_n(F^\times)\), which
  is `IsKPWeaklyEquivalent`.
- The classes. Since weak equivalence contains isomorphism,
  `KPIrrTwistClass` is in bijection with the set of
  \(X_n(F^\times)\)-orbits of isomorphism classes of irreducible
  genuine smooth representations with carriers in the universe `uV`:
  this is \(\mathrm{Irr}_{\epsilon,\sim}(G_\beta)\). The bijection is a
  remark and is not stated in Lean.

Kaplan, Lapid and Zou's Remark 4.4 (printed p. 1064, PDF p. 24), an
equivalent description of weak equivalence by twisting with characters
of \(G_\beta/H_\beta\), is not stated in this module.

### Generality

The Lean definitions are a generalization. Kaplan, Lapid and Zou work
with the groups \(G_\beta\) inside their cover \(G_r\) of
\(\mathrm{GL}_r(F)\) (§4.1, printed pp. 1061–1062, PDF pp. 21–22),
with coefficient group \(\mu_n\) and the same \(n\) in
\(X_n(F^\times)\). Here `G`, `ι` and `p` are arbitrary subject to
`hp` and `hpι`, the coefficient group `A` is arbitrary, and `n` is any
natural number with `(n : F) ≠ 0`, not tied to `A`. The definitions use
the group only through its group structure, its topology, `ι` and `p`.
In the two instances, the cocycle `σ` and the splitting `D` are
arbitrary, and these hypotheses do not fix the extension class.

The setting of Kaplan, Lapid and Zou, for their cover with parameter
\(c\), is obtained from the following inputs.

- `[NeZero n]` and `hζ : (primitiveRoots n F).Nonempty`: a primitive
  \(n\)-th root of unity in \(F\), equivalently
  \(\mathrm{Card}(\mu_n(F))=n\). The hypothesis `hn` then holds.
- `A := rootsOfUnity n F`, and `ε` any faithful character of it.
- `H : Fˣ →* Fˣ →* rootsOfUnity n F`: the \(n\)-th order Hilbert
  symbol \((\cdot,\cdot)_n\) of \(F\).
- `σ₀ : CentralTwoCocycle (Matrix.SpecialLinearGroup (Fin (r + 1)) F)
  (rootsOfUnity n F)`: a cocycle representing the central extension of
  \(\mathrm{SL}_{r+1}(F)\) by \(\mu_n(F)\) whose Steinberg symbol is
  \((\cdot,\cdot)_n^{-1}\) (Kaplan, Lapid and Zou, printed p. 1061).
- `σ := kpPullbackCocycle σ₀ H c` (module `Pullback`): the direct
  pullback of `σ₀` along the homomorphism
  \(j(g)=\operatorname{diag}(g,\det(g)^{-1})\), multiplied by
  \(H(\det g,\det h)^{c+1}\). By `kpPullbackCocycle_apply` this is
  `blsPullbackCocycle σ₀ H⁻¹`, the determinant-corrected pullback of
  Banks, Levy and Sepanski, §3, printed p. 146 (PDF p. 16), for the
  Steinberg symbol \(H^{-1}\), multiplied by \(H(\det g,\det h)^{c}\).
  `kpPullbackCocycle_apply` is an identity of formulas in the supplied
  `σ₀`; it involves no particular representative.
- `D := nonarchimedeanKPSplitData hζ σ₀ H c S s hs` (module
  `NonarchimedeanCoverTopology`), where `s : S →* σ₀.Extension` is a
  homomorphic splitting of `σ₀` over an open subgroup `S` of
  \(\mathrm{SL}_{r+1}(F)\) and `hs : ∀ u : S, (s u).right = u.val`
  says that it lifts the inclusion.

*The representative.* The extension class of `σ₀` does not determine
the cocycle `σ` pointwise. Kaplan, Lapid and Zou say on p. 1061 that
their cocycles are the ones explicated by Banks, Levy and Sepanski,
and they quote the block formula (4.3a) of Lemma 4.1 (2) (printed
p. 1062, PDF p. 22) from Banks, Levy and Sepanski, Theorem 11 (printed
p. 156, PDF p. 26). That theorem concerns the corrected pullback,
along the bottom-right embedding \(j\) of §3 (p. 146), of one
particular cocycle on \(\mathrm{SL}_{r+1}(F)\): the 2-cocycle of
Proposition 4 of their §2 (§2 begins on printed p. 140, PDF p. 10;
Proposition 4 is on printed pp. 142–143, PDF pp. 12–13), the factor
cocycle of the explicit section constructed there (Lemmas 2 and 3,
printed pp. 141–142). Lemma 4.1 (1) and (4.3a) refer to that representative.
On p. 1061 Kaplan, Lapid and Zou describe \(\sigma^{(0)}\) as the
pullback along \(g\mapsto\operatorname{diag}(\det(g)^{-1},g)\),
without a correction factor; Lemma 4.1 (1) (\(\sigma^{(c)}(x,y)=
(x,y)_n^{c}\) for \(r=1\)) and (4.3a) hold for the corrected cocycle,
and this page uses that normalization. When `σ₀` is this cocycle of
Banks, Levy and Sepanski, `σ` is pointwise the cocycle
\(\sigma^{(c)}\) in the normalization of Lemma 4.1 (1) and (4.3a),
namely \(\sigma^{(0)}\) multiplied by \((\det g_1,\det g_2)_n^{c}\)
(p. 1061). Any other representative of
the same extension of \(\mathrm{SL}_{r+1}(F)\) has the form
\(\sigma_0\cdot\delta b\) for a normalized cochain \(b\), and since
\(j\) is a homomorphism, `kpPullbackCocycle (σ₀ · δb) H c` is
`kpPullbackCocycle σ₀ H c` multiplied by the coboundary of
\(b\circ j\). It therefore defines an extension of
\(\mathrm{GL}_r(F)\) by \(\mu_n(F)\) isomorphic to the cover of Kaplan,
Lapid and Zou, by an isomorphism that is the identity on \(\mu_n(F)\)
and compatible with the projections, but it need not satisfy
(4.3a) pointwise: for instance, over \(F=\mathbb Q_3\) with \(n=2\),
\(r=2\), the pair \(g=\operatorname{diag}(3,1)\),
\(h=\operatorname{diag}(1,3)\) and a cochain \(b\) with
\(b(j(g))=b(j(h))=1\) and \(b(j(gh))=-1\) change the value at
\((g,h)\) by the sign \(-1\). These remarks are derived from the
cited sources and are not stated in Lean.

*The splitting.* Kazhdan and Patterson, Proposition 0.1.2 (printed
p. 42, PDF p. 9), give an open subgroup \(K\subseteq
\mathrm{GL}_{r'}(\mathfrak o_F)\) on which their cocycle of
\(\mathrm{GL}_{r'}(F)\) splits. On printed p. 43 (PDF p. 10) they
construct the lift \(\kappa^*\) for \(\mathrm{SL}_{r'}(F)\) and pull
it back to \(\mathrm{GL}_r(F)\) through the embedding padded with
powers of the determinant. For \(r'=r+1\), restricting such a splitting to
the open subgroup \(K\cap\mathrm{SL}_{r+1}(F)\) splits the
special-linear extension, and composing with an isomorphism of
extensions, identical on \(\mathrm{SL}_{r+1}(F)\) and on
\(\mu_n(F)\), from that extension to the one defined by `σ₀` gives a
splitting `s` as above, for whichever representative `σ₀` is chosen
(a derived remark).

If `σ₀` and `H` are not related in this way, the cocycle
`kpPullbackCocycle σ₀ H c` need not represent a Kazhdan–Patterson
cover. Weak equivalence does not involve the parameter \(c\) or the
cocycle beyond the group, the inclusion of the coefficients, the
projection and the topology it defines.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659): §4 preamble
(\(X_n(F^\times)\), \(F^{\times n}\)) and §4.1 (the covers
\(\sigma^{(c)}\)), printed p. 1061 (PDF p. 21); the covered Levi
\(G_\beta\), Lemma 4.1 and (4.3a), printed p. 1062 (PDF p. 22);
genuine representations, the twist \(\pi\chi\) and Definition 4.2,
printed p. 1063 (PDF p. 23); Remark 4.4, printed p. 1064 (PDF p. 24);
the bijection of weak equivalence classes in the paragraph following
Remark 4.9, printed p. 1066 (PDF p. 26).

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. Reine Angew. Math. 507 (1999), 131–163,
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131):
§2, the cocycle of Proposition 4 and the section of Lemmas 2 and 3,
printed pp. 140–143 (PDF pp. 10–13); §3, printed p. 146 (PDF p. 16),
the corrected cocycle; Theorem 11, printed p. 156 (PDF p. 26).

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142,
[doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770):
Proposition 0.1.2, printed p. 42 (PDF p. 9); the lift for the
special linear group and the padded embedding, printed p. 43
(PDF p. 10).
