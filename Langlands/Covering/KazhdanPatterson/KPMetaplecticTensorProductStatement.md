# Existence and uniqueness of the metaplectic tensor product for Kazhdan–Patterson covers

This module states `KPMetaplecticTensorProductStatement` and does not
prove it. Let \(F\) be a nonarchimedean local field containing a
primitive \(n\)-th root of unity, let \(H\) be the \(n\)-th Hilbert
symbol `KTheory.hilbertNormResiduePairing hζ` or its inverse, and take
the Kazhdan–Patterson covers of \(\mathrm{GL}_r(F)\) and of the blocks
\(\mathrm{GL}_{r_i}(F)\) of a standard Levi subgroup with parameter
\(c\), given by `steinbergKPCocycle` with Steinberg kernel characters
sending the Steinberg defects to \(H^{-1}\). Fix any comparison `m` of
the block cocycle with the cover of \(\mathrm{GL}_r(F)\), any open local
splittings of the covers, a faithful character \(\varepsilon\) of
\(\mu_n(F)\), irreducible genuine smooth representations \(\pi_i\) of
the block covers and a character \(\omega\) of the centre of the cover
of \(\mathrm{GL}_r(F)\). The statement says:

1. a genuine smooth representation \(\tau\) of the covered Levi with
   `IsGenuineMetaplecticTensorProduct … π ω τ` exists if and only if
   \(\omega\) is compatible with the tensor product of the restrictions
   of the \(\pi_i\) to their determinant-power subgroups (the Library's
   `CentralCharacterCompatible`);
2. any two genuine smooth representations of the covered Levi with this
   property are isomorphic.

The predicate is defined in the module
`GenuineMetaplecticTensorProduct`: \(\tau\) is irreducible, the centre
of the cover of \(\mathrm{GL}_r(F)\) acts on \(\tau\) through
\(\omega\), and some intertwiner from the tensor product of the
restrictions of the \(\pi_i\) into the restriction of \(\tau\) to the
determinant-power subgroup of the covered Levi is nonzero. The page of
that module shows that the metaplectic tensor products of Mezo and of
Kaplan, Lapid and Zou satisfy it, and that for a general cocycle the
predicate does not determine \(\tau\); the statement here is made only
for Kazhdan–Patterson covers.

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
  K-Theory*, §15. Kazhdan and Patterson (§0.1, printed p. 38, PDF p. 5)
  and Kaplan, Lapid and Zou (§4, printed p. 1061, PDF p. 21) take the
  \(n\)-th order Hilbert symbol from Weil, *Basic Number Theory*,
  XIII §5. The usual normalizations differ from one another at most by
  inversion: exchanging the two arguments inverts the symbol, which is
  antisymmetric, and replacing the arithmetic reciprocity map by the
  geometric one also inverts it. The statement admits both \(H\) and
  \(H^{-1}\) and does not decide which one is Weil's.
- `c : ℤ`, the Kazhdan–Patterson parameter.
- `B : BlockShape r` with block sizes \(r_i\) = `B.size i`, and
  `hB : 0 < B.length`.
- `hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center
  (TypeASteinbergGroup r F)` and, for each block,
  `hcᵢ i` the same for `B.size i`: the kernel of the projection of the
  Steinberg group of \(\mathrm{SL}_{r+1}(F)\) (resp.
  \(\mathrm{SL}_{r_i+1}(F)\)) onto the group is central.
- `ρ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F` and
  `ρᵢ i` on the kernels for the blocks, with
  `ρ (typeASteinbergDefect α x y) = H⁻¹ x y` and
  `ρᵢ i (typeASteinbergDefect α x y) = H⁻¹ x y` for every root \(\alpha\)
  and all \(x,y\in F^\times\): the Steinberg symbol of the extensions is
  the inverse of \(H\).
- With `σ := steinbergKPCocycle hc ρ n hn hA H c` and
  `κ i := steinbergKPCocycle (hcᵢ i) (ρᵢ i) n hn hA H 0`:
  `m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
  (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F)`, a comparison
  of the block cocycle with the pullback of `σ` along the block diagonal
  embedding, identical on the coefficients.
- `D : LocalSplitData (projection σ)` and
  `Dᵢ i : LocalSplitData (projection (twistedBlockCocycle B κ H c i))`,
  open local splittings, whose topologies the covers carry.
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`.
- `π i`, genuine smooth representations of the block covers
  `twistedBlockCocycle B κ H c i` (spaces in universe `u`), each
  irreducible: `(π i).obj.IsIrreducible`.
- `ω : Subgroup.center σ.Extension →* ℂˣ`.

## Conclusion

With the topology `D.topology` on `σ.Extension`, the statement is the
conjunction of:

1. `(∃ τ, IsGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π ω τ)`
   if and only if
   `CentralCharacterCompatible (coveredLeviAmbientCenter B σ)
   (coveredLeviPowerSubgroup B n σ) (coveredLeviCenterCharacter B σ ω)
   (coveredLeviBlockPowerTensor B n σ hn D ε κ H c m hA Dᵢ hB π).obj.representation`,
   where \(\tau\) ranges over genuine smooth representations of
   `leviPreimage B σ` with coefficient inclusion
   `leviPreimageCoefficientInclusion B σ`. Compatibility says that each
   element of the centre of the cover of \(\mathrm{GL}_r(F)\) lying in
   the determinant-power subgroup acts on the tensor product by the
   scalar \(\omega(z)\).
2. For any two such \(\tau,\tau'\) satisfying the predicate,
   `Nonempty (τ ≅ τ')` in the category of genuine smooth
   representations.

## The covers

Kaplan, Lapid and Zou, §4.1, printed pp. 1061–1063 (PDF pp. 21–23),
define the cover of \(\mathrm{GL}_r(F)\) with parameter \(c\) by the
cocycle \(\sigma^{(c)}=\sigma^{(0)}\cdot(\det,\det)_n^{c}\), where
\(\sigma^{(0)}\) comes from the cocycle on \(\mathrm{SL}_{r+1}(F)\)
whose Steinberg symbol is \((\cdot,\cdot)_n^{-1}\). On p. 1061 they
describe \(\sigma^{(0)}\) as the pullback of that cocycle along
\(g\mapsto\operatorname{diag}(\det(g)^{-1},g)\). Their Lemma 4.1 (1),
p. 1062 (\(\sigma^{(c)}(x,y)=(x,y)_n^{c}\) for \(r=1\), so
\(\sigma^{(0)}\) is trivial on \(\mathrm{GL}_1(F)\)), and their block
formula (4.3a), quoted from Banks, Levy and Sepanski, Theorem 11, are
those of the cocycle that Banks, Levy and Sepanski, §3, printed p. 146
(PDF p. 16), define with a determinant correction: for
\(\iota(g)=\operatorname{diag}(g,\det(g)^{-1})\) and Steinberg symbol
\(\mathsf c\) they set
\(\sigma_r(g,g')=\sigma_{\mathrm{SL}}(\iota(g),\iota(g'))\cdot
\mathsf c(\det g,\det g')^{-1}\). For
\(\mathsf c=(\cdot,\cdot)_n^{-1}\) the correction factor is
\((\det g,\det g')_n\). This page uses the normalization of Lemma 4.1
and (4.3a): \(\sigma^{(0)}\) is the corrected cocycle, and
\(\sigma^{(c)}\) is the direct pullback multiplied by
\((\det,\det)_n^{c+1}\). The direct pullback alone has parameter
\(-1\). This matches Kazhdan and Patterson, §0.1, printed p. 43
(PDF p. 10): they embed \(\mathrm{GL}_r\) into
\(\mathrm{SL}_{r'}\) with added diagonal entries
\((\det g)^{t_1},\dots,(\det g)^{t_{r'-r}}\), \(\sum_j t_j=-1\), and
obtain the parameter \(c=-1+\sum_{i<j}t_it_j\), which is \(-1\) for
the single entry \(\det(g)^{-1}\). Kaplan, Lapid and Zou place
\(\det(g)^{-1}\) in the top-left corner, Banks, Levy and Sepanski and
the Library's `determinantEmbedding` (module `Pullback`) in the
bottom-right corner. The two embeddings differ by conjugation by an
element of \(\mathrm{SL}_{r+1}(F)\), a cyclic permutation matrix with
one entry replaced by \(\pm1\), and the pullback of a central
extension along an inner automorphism is isomorphic to the extension.
So the placement does not change the cover (a derived remark).

The Library's `steinbergKPCocycle hc ρ n hn hA H c` (module
`SteinbergPushout`) is a representative, for a normalized Bruhat
section, of the pushout of the Steinberg extension along `ρ` with the
determinant twist by \(H\) and \(c\). `steinbergKPCocycle_equiv`
identifies its extension with that of
`kpPullbackCocycle (steinbergPushoutCocycle hc ρ) H c`. By definition
(module `Pullback`), that cocycle is the direct pullback along
`determinantEmbedding` multiplied pointwise by
`determinantTwist H (c + 1)`, \(H(\det g,\det h)^{c+1}\).
`kpPullbackCocycle_apply` writes it as
`blsPullbackCocycle (steinbergPushoutCocycle hc ρ) H⁻¹`, the
Banks–Levy–Sepanski corrected cocycle for the Steinberg symbol
\(H^{-1}\), times `determinantTwist H c`. With the hypotheses on `ρ`
and `ρᵢ`, the Steinberg symbol is \(H^{-1}\), so `σ` defines the
cover given by \(\sigma^{(c)}\), and `κ i` the cover of
\(\mathrm{GL}_{r_i}(F)\) given by \(\sigma^{(0)}\), in the
normalization of Lemma 4.1 and (4.3a). By `powerBruhatKPCocycle_apply` (module `CorootConjugation`),
which unfolds `steinbergKPCocycle`, its value at \((g,h)\) is a factor
that does not involve \(c\) times `determinantTwist H c (g, h)`
\(=H(\det g,\det h)^{c}\). Since `determinantTwist H 0` is trivial,
`steinbergKPCocycle hc ρ n hn hA H c` is
`steinbergKPCocycle hc ρ n hn hA H 0` multiplied pointwise by
`determinantTwist H c`, and `twistedBlockCocycle B κ H c i` agrees
pointwise with `steinbergKPCocycle (hcᵢ i) (ρᵢ i) n hn hA H c`: the
block covers are the Kazhdan–Patterson covers of the
\(\mathrm{GL}_{r_i}(F)\) with the same parameter, as in Kaplan, Lapid
and Zou, §4.2 (printed p. 1064, PDF p. 24). The Library statement
`BLSBlockFormulaStatement` asserts, under its hypotheses, the pointwise
identity between `steinbergKPCocycle hc ρ n hn hA H c` on the image of
the block diagonal embedding and `blockLeviCocycle B κ H c` for these
`κ`; this module does not use it, and takes the comparison `m` as data.
Two comparisons differ by a homomorphism from the Levi to
\(\mu_n(F)\), which factors through the block determinants and is
trivial on the determinant-power subgroup, so the tensor product in the
statement does not depend on `m` (this is not proved here).

The local splittings `D` and `Dᵢ` are arbitrary. That the covers split
over an open subgroup is Kazhdan and Patterson, Proposition 0.1.2,
printed p. 42 (PDF p. 9).

## Derivation

The statement is derived from Kaplan, Lapid and Zou and from Mezo; it
is not stated in either source in this form. Below, \(G_\beta\) is the
covered Levi, \(H_\beta\) its determinant-power subgroup, \(Z(G_r)\)
the centre of the cover of \(\mathrm{GL}_r(F)\), and
\(Z_{r,\mathrm{sml}}\) the preimage of the scalars \(\lambda I_r\) with
\(\lambda\in F^{\times n}\). References to Kaplan, Lapid and Zou give
printed pages; the PDF page is the printed page minus 1040.

*Compatibility.* By (4.3c), p. 1062, \(Z(G_r)\) is the preimage of the
scalars \(\lambda I_r\) with \(\lambda^{rc'-1}\in F^{\times n}\), where
\(c'=2c+1\). If such a scalar also lies in \(H_\beta\), then
\(\lambda^{r_i}\in F^{\times n}\) for every \(i\), hence
\(\lambda^{d}\in F^{\times n}\) for \(d=\gcd_i r_i\), which divides
\(r\); so \(\lambda^{rc'}\in F^{\times n}\) and \(\lambda\in
F^{\times n}\). Thus \(Z(G_r)\cap H_\beta=Z_{r,\mathrm{sml}}\). The
block components \(\lambda I_{r_i}\) of its elements are central in the
block covers by (4.3b), p. 1062, so they act on each irreducible
\(\pi_i\) by its central character \(\omega_i\), and compatibility is
the condition (4.7) of Remark 4.8, p. 1065, under which Kaplan, Lapid
and Zou call \(\omega\) compatible with \((\omega_1,\dots,\omega_k)\).

*Existence.* If \(\omega\) is compatible, the tensor product of the
restrictions is a finite direct sum of irreducible representations
(each restriction of \(\pi_i\) to the finite-index open normal
determinant-power subgroup is, and tensor products of irreducible smooth
representations are irreducible), and \(\omega\) is compatible with
each summand. Mezo's construction, §4, printed pp. 88–92 (PDF
pp. 5–9), produces from a summand an irreducible representation of
\(G_\beta\) satisfying the predicate (see the page of
`GenuineMetaplecticTensorProduct`); the Library's
`exists_irreducible_coveredLeviCoinduction` (module
`MetaplecticTensorExistence`) formalizes its Steps 2–4. Equally, the
metaplectic tensor product \((\pi_1\otimes\cdots\otimes\pi_k)_\omega\)
of (4.8), p. 1066, satisfies the predicate. Conversely, if \(\tau\)
satisfies the predicate and \(f(y)\neq0\), an element \(z\in
Z(G_r)\cap H_\beta\) acts on \(f(y)\) by \(\omega(z)\) and, through
\(f\), by the scalar by which it acts on the tensor product, so the two
agree.

*Uniqueness.* Let \(\tau\) and \(\tau'\) satisfy the predicate. The
irreducible constituents of the restriction of \(\pi_i\) to its
determinant-power subgroup are conjugate under the block cover, and by
(4.3d), p. 1062, conjugation by an element of \(G_\beta\) acts on
\(H_\beta\) block by block, since the cross-block commutators
\((\det g_i,\det h_j)_n^{c'}\) vanish when \(\det h_j\in F^{\times n}\).
So the constituents of the tensor product form one orbit under
conjugation by \(G_\beta\), and the restrictions of \(\tau\) and
\(\tau'\) to \(H_\beta\) share a constituent \(\rho\). Since
\(G_\beta/H_\beta\) is finite and abelian, \(\tau'\) is a constituent
of the induced representation of \(\rho\), which embeds in
\(\bigoplus_\chi\tau\chi\) over the characters \(\chi\) of
\(G_\beta/H_\beta\); so \(\tau'\simeq\tau\chi\) for some \(\chi\), and
\(\chi\) is trivial on \(Z(G_r)\) because both central characters
restrict to \(\omega\) there. By Lemma 4.3 and Remark 4.4, p. 1064
(using Remark 3.11, p. 1054, and (4.3f), (4.3g), p. 1063), the twist
\(\tau\chi\) depends up to isomorphism only on the restriction of
\(\chi\) to \(Z(G_r)\); hence \(\tau'\simeq\tau\). Lemma 4.3 rests on
the non-degeneracy of the Hilbert symbol in the form (4.1),
p. 1061, which is where the Kazhdan–Patterson covers are used.

For a general cocycle the uniqueness fails; the page of
`GenuineMetaplecticTensorProduct` gives a counterexample with the
trivial cocycle.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659): §4.1,
(4.1) and the covers, printed p. 1061; Lemma 4.1, (4.3a)–(4.3d),
p. 1062; (4.3e)–(4.3g), p. 1063; Lemma 4.3 and Remark 4.4, p. 1064;
Corollary 4.7 and Remark 4.8, p. 1065; (4.8), p. 1066; Proposition
3.10, p. 1051; Remark 3.11, p. 1054.

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85):
§4, printed pp. 88–92 (PDF pp. 5–9).

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142,
[doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770): §0.1,
printed pp. 38–43 (PDF pp. 5–10), in particular the embeddings into
\(\mathrm{SL}_{r'}\) and the parameter formula on p. 43.

Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. Reine Angew. Math. 507 (1999), 131–163,
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131):
§3, printed p. 146 (PDF p. 16), the embedding \(\iota\) and the
corrected cocycle \(\sigma_r\) defined before Lemma 1; Theorem 11,
printed pp. 156–157 (PDF pp. 26–27).
