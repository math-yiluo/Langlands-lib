# Irreducibility of products of two cuspidal genuine representations

This module states `KPTwoCuspidalProductStatement`, Proposition 6.10
of Kaplan, Lapid and Zou (printed p. 1081, PDF p. 41), and does not
prove it. Let \(F\) be a nonarchimedean local field containing a
primitive \(n\)-th root of unity, let \(H\) be the \(n\)-th Hilbert
symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse, and let
\(G_s\), for \(s\in\mathbb N\), be the Kazhdan–Patterson covers of
\(\mathrm{GL}_s(F)\) with parameter \(c\), given by the Steinberg
pushouts `steinbergKPCocycle` with Steinberg kernel characters sending
the Steinberg defects to \(H^{-1}\), multiplied by the determinant
twist \(H(\det,\det)^c\). Fix open local splittings of all the covers
and a faithful character \(\varepsilon\) of \(\mu_n(F)\). For genuine
smooth representations \(\rho_1,\rho_2\) of \(G_{r_1},G_{r_2}\), a
comparison `m` of the block cocycle with the cover of
\(\mathrm{GL}_{r_1+r_2}(F)\) and a character \(\omega\) of the centre
of that cover, the product \((\rho_1\times\rho_2)_\omega\) is
represented by the normalized induction, from the covered Levi of the
two-block shape \((r_1,r_2)\), of any genuine smooth representation
\(\tau\) of the covered Levi with
`IsGenuineMetaplecticTensorProduct … (twoBlocksFamily h₁ h₂ ρ₁ ρ₂) ω τ`.
The statement says, for irreducible quasicuspidal \(\rho_1,\rho_2\),
\(\rho\):

1. if \(r_1\ne r_2\), every such product is irreducible;
2. if \(r_1=r_2\), every such product is irreducible unless
   \(\rho_1\nu^s\) is weakly equivalent to \(\rho_2\) for some real
   \(s\);
3. there is a real \(s_0>0\) such that, for every real \(s\), every
   such product \((\rho\times\rho\nu^s)_\omega\) is reducible exactly
   when \(s=s_0\) or \(s=-s_0\).

Parts 1 and 2 together are part (1) of Proposition 6.10, and part 3 is
its part (2).

## Hypotheses

The statement quantifies over the following data, in one universe `u`.

- `F : Type u` with `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`.
- `n : ℕ` with `[NeZero n]` and `hζ : (primitiveRoots n F).Nonempty`,
  so that \(\mu_n(F)\) = `rootsOfUnity n F` has order \(n\);
  `hn : (n : F) ≠ 0` and `hA : ∀ a : rootsOfUnity n F, a ^ n = 1`. Both
  follow from `hζ` and the definition of `rootsOfUnity`; they are
  binders because `steinbergKPCocycle` takes them as arguments.
- `H : Fˣ →* Fˣ →* rootsOfUnity n F` with
  `H = KTheory.hilbertNormResiduePairing hζ ∨
  H = (KTheory.hilbertNormResiduePairing hζ)⁻¹`. The Library's
  `hilbertNormResiduePairing hζ a b` is `hilbertNormResidue hζ a b`, the
  arithmetic Artin symbol of \(a\) acting on an \(n\)-th root of \(b\),
  in the normalization of Milnor, *Introduction to Algebraic
  K-Theory*, §15. Kaplan, Lapid and Zou (§4, printed p. 1061, PDF
  p. 21) take the \(n\)-th order Hilbert symbol from Weil, *Basic
  Number Theory*, XIII §5. The usual normalizations differ from one
  another at most by inversion: exchanging the two arguments inverts
  the symbol, which is antisymmetric, and replacing the arithmetic
  reciprocity map by the geometric one also inverts it. The statement
  admits both \(H\) and \(H^{-1}\) and does not decide which one is
  Weil's.
- `c : ℤ`, the Kazhdan–Patterson parameter.
- For every `s : ℕ`:
  `hc s : (typeASteinbergProjection s F).ker ≤ Subgroup.center
  (TypeASteinbergGroup s F)` (the kernel of the projection of the
  Steinberg group of \(\mathrm{SL}_{s+1}(F)\) onto the group is
  central), and
  `ψ s : (typeASteinbergProjection s F).ker →* rootsOfUnity n F` with
  `ψ s (typeASteinbergDefect α x y) = H⁻¹ x y` for every root
  \(\alpha\) and all \(x,y\in F^\times\): the Steinberg symbol of the
  extension is the inverse of \(H\). These are the inputs of
  `steinbergKPCocycle`, given for all sizes at once so that the covers
  of \(\mathrm{GL}_{r_1}(F)\), \(\mathrm{GL}_{r_2}(F)\) and
  \(\mathrm{GL}_{r_1+r_2}(F)\) belong to one family.
- The covers, as `let` bindings:
  `K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` and
  `G s := (K s).pointwiseMul (determinantTwist H c)`, both
  `CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)`.
- `D s : LocalSplitData (projection (G s))` for every `s`, open local
  splittings, whose topologies `(D s).topology` the covers carry.
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`.

Each part then quantifies over further data, with the following
conventions. A *genuine representation of `G s`* is an object of
`GenuineSmoothRep.{u, u, u} (inl (G s)) ε` for the topology
`(D s).topology` (spaces in universe `u`). It is *irreducible* when
`.obj.IsIrreducible` holds, and *quasicuspidal* when
`IsKPQuasicuspidal (G s) (D s) hn ρ.obj.representation` holds (module
`KPTwoCuspidalProduct`). For `h₁ : 0 < r₁` and `h₂ : 0 < r₂`, let
`B := Shahidi.twoBlocks r₁ r₂ h₁ h₂` (block sizes `![r₁, r₂]`). The
data of a product are:

- `m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K
  (B.size i)) H c) (G (r₁ + r₂)) (MonoidHom.id (rootsOfUnity n F))
  (B.leviEmbedding F)`, a comparison of the block cocycle with the
  pullback of `G (r₁ + r₂)` along the block diagonal embedding,
  identical on the coefficients;
- `ω : Subgroup.center (G (r₁ + r₂)).Extension →* ℂˣ`;
- `τ`, a genuine smooth representation of `leviPreimage B (G (r₁ +
  r₂))` with coefficient inclusion `leviPreimageCoefficientInclusion B
  (G (r₁ + r₂))`, for the topology `(D (r₁ + r₂)).topology`, with
  `IsGenuineMetaplecticTensorProduct B n (G (r₁ + r₂)) hn (D (r₁ + r₂))
  ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i))
  Nat.zero_lt_two (twoBlocksFamily h₁ h₂ ρ₁ ρ₂) ω τ`.

In the predicate, the block covers are
`twistedBlockCocycle B (fun i => K (B.size i)) H c i`, which is
`(K (B.size i)).pointwiseMul (determinantTwist H c)`, that is
`G (B.size i)` by definition; so `twoBlocksFamily h₁ h₂ ρ₁ ρ₂`
(module `KPTwoCuspidalProduct`) is a family of block representations of
the right types. The product is
`(kpNormalizedInduction (G (r₁ + r₂)) (D (r₁ + r₂)) hn ε B).obj τ`
(module `GenuineParabolicFunctors`), a genuine smooth representation of
`G (r₁ + r₂)`; the type of `τ` is the source of this functor because
`leviPreimageCoefficientInclusion B σ` is `leviCoefficientInclusion σ
B` by definition (`leviPreimageCoefficientInclusion_eq_leviCoefficientInclusion`,
by `rfl`).

Weak equivalence on `G r` is `IsKPWeaklyEquivalent (inl (G r))
(projection (G r)) (D r).continuous_projection (projection_inl (G r)) n
hn ε` (module `KPWeakEquivalence`), and the twist by \(\nu^s\) is
`kpRealPowerTwist (inl (G r)) (projection (G r))
(D r).continuous_projection (projection_inl (G r)) ε s` (module
`KPTwoCuspidalProduct`).

## Conclusion

The statement is the conjunction of three parts.

1. For all `r₁ r₂ : ℕ`, `h₁ : 0 < r₁`, `h₂ : 0 < r₂` with `r₁ ≠ r₂`,
   all irreducible quasicuspidal genuine representations `ρ₁` of
   `G r₁` and `ρ₂` of `G r₂`, and all `m`, `ω`, `τ` as above: the
   product `(kpNormalizedInduction (G (r₁ + r₂)) (D (r₁ + r₂)) hn ε
   B).obj τ` is irreducible.
2. For all `r : ℕ`, `h : 0 < r`, all irreducible quasicuspidal genuine
   representations `ρ₁ ρ₂` of `G r`, and all `m`, `ω`, `τ` as above
   for `B := Shahidi.twoBlocks r r h h` and the pair `ρ₁, ρ₂`: the
   product is irreducible, or there is `s : ℝ` such that
   `(kpRealPowerTwist … s).obj ρ₁` is weakly equivalent to `ρ₂`.
3. For all `r : ℕ`, `h : 0 < r` and every irreducible quasicuspidal
   genuine representation `ρ` of `G r`, there is `s₀ : ℝ` with
   `0 < s₀` such that for all `m`, all `s : ℝ`, all `ω` and all `τ` as
   above for `B := Shahidi.twoBlocks r r h h` and the pair `ρ`,
   `(kpRealPowerTwist … s).obj ρ`: the product is not irreducible if
   and only if `s = s₀ ∨ s = -s₀`.

## The covers

Kaplan, Lapid and Zou, §4.1, printed pp. 1061–1063 (PDF pp. 21–23),
define the cover of \(\mathrm{GL}_r(F)\) with parameter \(c\) by the
cocycle \(\sigma^{(c)}=\sigma^{(0)}\cdot(\det,\det)_n^{c}\), where
\(\sigma^{(0)}\) comes from the cocycle on \(\mathrm{SL}_{r+1}(F)\)
whose Steinberg symbol is \((\cdot,\cdot)_n^{-1}\). Their Lemma 4.1
(1), p. 1062 (\(\sigma^{(c)}(x,y)=(x,y)_n^{c}\) for \(r=1\)), and
their block formula (4.3a), quoted from Banks, Levy and Sepanski,
Theorem 11, are those of the cocycle that Banks, Levy and Sepanski,
§3, printed p. 146 (PDF p. 16), define with a determinant correction:
for \(\iota(g)=\operatorname{diag}(g,\det(g)^{-1})\) and Steinberg
symbol \(\mathsf c\) they set
\(\sigma_r(g,g')=\sigma_{\mathrm{SL}}(\iota(g),\iota(g'))\cdot
\mathsf c(\det g,\det g')^{-1}\). This page uses that normalization of
\(\sigma^{(0)}\).

The Library's `steinbergKPCocycle hc ρ n hn hA H c` (module
`SteinbergPushout`) is a representative, for a normalized Bruhat
section, of the pushout of the Steinberg extension along `ρ` with the
determinant twist by \(H\) and \(c\). `steinbergKPCocycle_equiv`
identifies its extension with that of
`kpPullbackCocycle (steinbergPushoutCocycle hc ρ) H c`, and
`kpPullbackCocycle_apply` (module `Pullback`) writes that cocycle as
`blsPullbackCocycle (steinbergPushoutCocycle hc ρ) H⁻¹`, the
Banks–Levy–Sepanski corrected cocycle for the Steinberg symbol
\(H^{-1}\), times `determinantTwist H c`. With the hypotheses on
`ψ s`, the Steinberg symbol is \(H^{-1}\), so `K s` defines the cover
given by \(\sigma^{(0)}\) on \(\mathrm{GL}_s(F)\). By
`powerBruhatKPCocycle_apply` (module `CorootConjugation`), which
unfolds `steinbergKPCocycle`, the value of
`steinbergKPCocycle (hc s) (ψ s) n hn hA H c` at \((g,h)\) is a factor
that does not involve \(c\) times `determinantTwist H c (g, h)`
\(=H(\det g,\det h)^{c}\). Since `determinantTwist H 0` is trivial,
`G s = (K s).pointwiseMul (determinantTwist H c)` agrees pointwise with
`steinbergKPCocycle (hc s) (ψ s) n hn hA H c`, the cover \(G_s\) with
parameter \(c\). The family uses the form `G s` so that the block covers
of the two-block Levi in `IsGenuineMetaplecticTensorProduct`, namely
`twistedBlockCocycle`, are the covers `G r₁` and `G r₂` themselves, as
in Kaplan, Lapid and Zou, §4.2 (printed p. 1064, PDF p. 24), where the
blocks of \(G_\beta\) are the covers \(G_{r_i}\) with the same
parameter.

The local splittings `D s` are arbitrary, and the statement does not
assert that they exist. In the source the covers split over open
subgroups: Kazhdan and Patterson, Proposition 0.1.2 (printed p. 42,
PDF p. 9), split their cover of \(\mathrm{GL}_{r'}(F)\) over an open
subgroup of \(\mathrm{GL}_{r'}(\mathfrak o_F)\), and on printed p. 43
(PDF p. 10) they construct the corresponding lift for
\(\mathrm{SL}_{r'}(F)\) and pull it back to \(\mathrm{GL}_r(F)\)
through the embedding padded with powers of the determinant. This
module does not transfer such a splitting to the covers `G s` along an
isomorphism of extensions.

## Comparison with Kaplan, Lapid and Zou

References give printed pages of Kaplan, Lapid and Zou; the PDF page is
the printed page minus 1040. Proposition 6.10 (p. 1081) reads:

> (1) Let \(\rho_i\) be irreducible genuine cuspidal representations of
> \(G_{r_i}\), where \(i=1,2\). Then, \((\rho_1\times\rho_2)_\omega\) is
> irreducible unless \(r_1=r_2\) and \([\rho_1\nu^s]=[\rho_2]\) for
> some real number \(s\).
>
> (2) Let \(\rho\) be a genuine irreducible cuspidal representation of
> \(G_r\). Then, there is a unique positive real number \(s_\rho\) such
> that \((\rho\times\rho\nu^{s_\rho})_\omega\) is reducible. Moreover,
> for \(s\in\mathbb R\), \((\rho\times\rho\nu^s)_\omega\) is reducible
> if and only if \(s=\pm s_\rho\).

The correspondence is as follows.

- *Genuine, irreducible, cuspidal.* A genuine representation is one on
  which \(\mu_n\) acts by \(\varepsilon\) (p. 1063), which is
  `GenuineSmoothRep (inl (G s)) ε`. Cuspidality (§5.4, p. 1070) is the
  vanishing of all proper Jacquet modules; the page of the module
  `KPTwoCuspidalProduct` explains why `IsKPQuasicuspidal` expresses it.
- *\(\nu\) and \([\cdot]\).* \(\nu=|\det|\circ p\) (p. 1072), so
  \(\rho\nu^s\) is `kpRealPowerTwist … s` applied to \(\rho\).
  \([\pi]\) is the weak equivalence class of \(\pi\) (Definition 4.2,
  p. 1063), so \([\rho_1\nu^s]=[\rho_2]\) is `IsKPWeaklyEquivalent`
  between `(kpRealPowerTwist … s).obj ρ₁` and `ρ₂`.
- *The product.* For a composition \(\beta\) of \(r\), Kaplan, Lapid
  and Zou define
  \((\pi_1\times\cdots\times\pi_k)_\omega:=i_\beta((\pi_1\otimes\cdots\otimes\pi_k)_\omega)\)
  (§5.2, p. 1069), where \(\omega\) is a genuine character of the
  centre \(Z(G_r)\) compatible with the central characters of the
  \(\pi_i\) (Remark 4.8, p. 1065), \((\cdot)_\omega\) is the
  metaplectic tensor product (4.8) (p. 1066), and \(i_\beta\) is
  normalized parabolic induction. Here \(\beta=(r_1,r_2)\) is
  `Shahidi.twoBlocks r₁ r₂ h₁ h₂` and \(i_\beta\) is
  `kpNormalizedInduction`. The page of the module
  `GenuineMetaplecticTensorProduct` shows that the tensor product of
  Kaplan, Lapid and Zou satisfies `IsGenuineMetaplecticTensorProduct`
  with \(e=n\), and gives a derived argument (not formalized) that for
  Kazhdan–Patterson covers and irreducible block representations the
  predicate determines \(\tau\) up to isomorphism. So each `τ` in the
  statement is \((\rho_1\otimes\rho_2)_\omega\), and the products in
  the statement are the products of Proposition 6.10. Irreducibility is
  invariant under isomorphism, so quantifying over all such `τ`
  expresses the claim about \((\rho_1\times\rho_2)_\omega\).
- *Part (1).* The Lean statement splits it by whether the block sizes
  are equal. For \(r_1\ne r_2\) the exception cannot occur, which is
  part 1. For \(r_1=r_2=r\) both representations live on `G r`, and the
  exception is stated without a cast, which is part 2.
- *Part (2).* Part 3 gives \(s_0\) with the stated equivalence for
  every \(s\), every comparison `m`, every \(\omega\) and every product
  `τ`. Kaplan, Lapid and Zou state the reducibility for any compatible
  \(\omega\); the Lean statement likewise quantifies over all
  \(\omega\) and all `τ`.

### What the statement does not assert

The statement does not assert that a product exists. If, for some
\(s\), no `m`, \(\omega\) and `τ` satisfying the predicate existed,
part 3 would say nothing about that \(s\). In the source the products
exist: a comparison `m` exists by the block formula of Banks, Levy and
Sepanski (Kaplan, Lapid and Zou, Lemma 4.1 (2) and (4.3a), p. 1062),
which holds pointwise for the representatives of Banks, Levy and
Sepanski; the existence of a comparison depends only on the
cohomology classes, since replacing each block cocycle `K (B.size i)`
by \(K\cdot\delta b_i\) multiplies `blockLeviCocycle` by the
coboundary of \(\operatorname{diag}(g_1,g_2)\mapsto b_1(g_1)b_2(g_2)\),
and replacing the ambient cocycle by a cohomologous one multiplies its
pullback by a pulled-back coboundary (a derived remark);
an irreducible genuine \(\rho_i\) has a central character
\(\omega_i\), and Kaplan, Lapid and Zou define the metaplectic tensor
product (4.8) (p. 1066) for every character \(\omega\) of
\(Z(G_r)\) compatible with \((\omega_1,\omega_2)\). By Remark 4.8
(p. 1065), compatibility (4.7) prescribes \(\omega\) only on the
subgroup \(Z_{r,\mathrm{sml}}\) of the commutative group \(Z(G_r)\),
and a character of a subgroup of a commutative group extends to it
because \(\mathbb C^\times\) is divisible; so compatible characters
exist (a derived remark). With existence,
the uniqueness of \(s_\rho\) in part (2) follows from the equivalence
in part 3: a reducible product at \(s>0\) forces \(s=s_0\).

### Generality

The statement is made only for the Kazhdan–Patterson covers described
above. The representations are required to be irreducible and
quasicuspidal; smoothness is part of the genuine smooth category, and
admissibility is not assumed. The
comparison `m` is arbitrary; two comparisons differ by a homomorphism
from the block diagonal group to \(\mu_n(F)\), which is trivial on the
determinant-power subgroup, as explained on the page of
`GenuineMetaplecticTensorProduct`.

## Proof in the source

Kaplan, Lapid and Zou deduce part (1) from Renard, Théorème VII 1.3,
whose proof works in the covering case in view of their
Proposition 4.13. For part (2) they reduce to unitary \(\rho\); the
irreducibility of \((\rho\times\rho)_\omega\) follows from their
Theorem 6.2 (§6, on the intertwining operator of the two-block
parabolic induction from \(\rho\otimes\rho\)) by a standard
result, or by the argument of Lapid and Mínguez, Lemma A.5; the
existence of \(s>0\) with \((\rho\times\rho\nu^s)_\omega\) reducible
follows from Theorem 6.2 and a unitarizability argument (Zelevinsky,
§1.11); the uniqueness of \(s_\rho\) is proved in §7 (p. 1082),
following Lapid and Mínguez, Lemma A.3.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659): §4 and §4.1,
the Hilbert symbol and the covers \(\sigma^{(c)}\), printed p. 1061
(PDF p. 21); Lemma 4.1 and (4.3a), printed p. 1062 (PDF p. 22);
genuine representations and Definition 4.2, printed p. 1063 (PDF
p. 23); §4.2, printed p. 1064 (PDF p. 24); Remark 4.8, printed p. 1065
(PDF p. 25); (4.8), printed p. 1066 (PDF p. 26); the
Bernstein–Zelevinsky product, §5.2, printed p. 1069 (PDF p. 29);
cuspidality, §5.4, printed p. 1070 (PDF p. 30); \(\nu\), §6.1, printed
p. 1072 (PDF p. 32); Proposition 6.10 and its proof, printed p. 1081
(PDF p. 41); uniqueness of \(s_\rho\), §7.1, printed p. 1082 (PDF
p. 42).

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. Reine Angew. Math. 507 (1999), 131–163,
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131):
§3, printed p. 146 (PDF p. 16), the corrected cocycle.

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142,
[doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770):
Proposition 0.1.2, printed p. 42 (PDF p. 9); the lift for the
special linear group and the padded embedding, printed p. 43
(PDF p. 10).

Renard, *Représentations des groupes réductifs p-adiques*, Cours
Spécialisés 17, Société Mathématique de France, 2010: Théorème VII 1.3.

Lapid and Mínguez, *On parabolic induction on inner forms of the
general linear group over a non-archimedean local field*, Selecta
Math. (N.S.) 22 (2016), 2347–2400,
[doi:10.1007/s00029-016-0281-7](https://doi.org/10.1007/s00029-016-0281-7):
Lemmas A.3 and A.5.

Zelevinsky, *Induced representations of reductive p-adic groups. II.
On irreducible representations of GL(n)*, Ann. Sci. École Norm. Sup.
(4) 13 (1980), 165–210: §1.11.
