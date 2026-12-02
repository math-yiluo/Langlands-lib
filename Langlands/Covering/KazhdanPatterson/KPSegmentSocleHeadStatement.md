# The socle and cosocle of the standard module of a segment

This module states `KPSegmentSocleHeadStatement`, the first part of
Proposition 7.2 of Kaplan, Lapid and Zou (printed p. 1082, PDF p. 42),
and does not prove it. Let \(F\) be a nonarchimedean local field
containing a primitive \(n\)-th root of unity, let \(H\) be the
\(n\)-th Hilbert symbol `KTheory.hilbertNormResiduePairing hζ` or its
inverse, and let \(G_s\), for \(s\in\mathbb N\), be the
Kazhdan–Patterson covers of \(\mathrm{GL}_s(F)\) with parameter \(c\),
given by the Steinberg pushouts `steinbergKPCocycle` with Steinberg
kernel characters sending the Steinberg defects to \(H^{-1}\),
multiplied by the determinant twist \(H(\det,\det)^c\). Fix open local
splittings of all the covers and a faithful character
\(\varepsilon\) of \(\mu_n(F)\).

Let \(\Delta=[a,b]_\rho\) be a segment (module `KPSegment`) whose base
\(\rho\) is an irreducible quasicuspidal genuine smooth representation
of \(G_{r_0}\) and whose exponent \(s_0\) is the reducibility exponent
of \(\rho\) (`IsKPReducibilityExponent`), so that
\(\nu_\rho=\nu^{s_0}\). Let \(\omega\) be a character of the centre of
\(G_{\deg\Delta}\), and let \(\tau\) and \(\tau'\) be metaplectic
tensor products, for \(\omega\), of
\((\rho\nu_\rho^{a},\dots,\rho\nu_\rho^{b})\) and of
\((\rho\nu_\rho^{b},\dots,\rho\nu_\rho^{a})\) on the covered Levi of
the block shape \((r_0,\dots,r_0)\). Write \(P\) and \(P'\) for their
normalized inductions to \(G_{\deg\Delta}\), which represent
\(\Pi(\Delta)_\omega\) and \(\overleftarrow{\Pi}(\Delta)_\omega\). The
statement says:

1. some irreducible genuine smooth representation \(Z\) of
   \(G_{\deg\Delta}\) is the unique irreducible subrepresentation of
   \(P\), occurs with multiplicity one in a composition series of
   \(P\), and is the unique irreducible quotient of \(P'\);
2. some irreducible genuine smooth representation \(L\) of
   \(G_{\deg\Delta}\) is the unique irreducible quotient of \(P\),
   occurs with multiplicity one in a composition series of \(P\), and
   is the unique irreducible subrepresentation of \(P'\).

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
  of \(\mathrm{GL}_{r_0}(F)\), \(\mathrm{GL}_{2r_0}(F)\) and
  \(\mathrm{GL}_{\deg\Delta}(F)\) belong to one family.
- The covers, as `let` bindings:
  `K s := steinbergKPCocycle (hc s) (ψ s) n hn hA H 0` and
  `G s := (K s).pointwiseMul (determinantTwist H c)`, both
  `CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)`.
- `D s : LocalSplitData (projection (G s))` for every `s`, open local
  splittings, whose topologies `(D s).topology` the covers carry.
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`.

A *genuine representation of `G s`* is an object of
`GenuineSmoothRep.{u, u, u} (inl (G s)) ε` for the topology
`(D s).topology` (spaces in universe `u`). It is *irreducible* when
`.obj.IsIrreducible` holds.

### The segment

- `Δ : KPSegment.{u, u, u} G D ε` (module `KPSegment`): a genuine
  representation `Δ.base` of `G Δ.rank` (\(\rho\), with
  \(r_0=\) `Δ.rank` \(>0\)), a real number `Δ.exponent` (\(s_0\)), an
  integer `Δ.start` (\(a\)) and a positive number `Δ.length` of
  integer positions \(a,\dots,b\) (\(b-a+1\)).
- `Δ.base` is irreducible, and
  `IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation`
  holds (module `KPTwoCuspidalProduct`). The coinvariants under
  the canonically lifted unipotent radical of every proper standard
  parabolic subgroup vanish.
- `IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base
  Δ.exponent` (module `KPSegment`): `0 < Δ.exponent`, and for every
  real \(s\), every metaplectic tensor product of
  \((\rho,\rho\nu^{s})\) on the covered Levi of the two-block shape
  \((r_0,r_0)\) of \(2r_0\), for every comparison and every character
  of the centre of `G (r₀ + r₀)`, has a normalized induction that is
  reducible exactly when \(s=\pm s_0\).

`Δ.degree` is `Δ.length * Δ.rank` (\(\deg\Delta\)), and `Δ.shape` is the
block shape `GeneralLinear.BlockShape.uniform Δ.length Δ.rank
Δ.rank_pos` \((r_0,\dots,r_0)\) of `Δ.degree`. `Δ.factors i` is
\(\rho\nu^{s_0(a+i)}=\rho\nu_\rho^{a+i}\) and `Δ.factorsDown i` is
\(\rho\nu_\rho^{b-i}\), for the blocks `i : Fin Δ.shape.length`; the
twist is `kpRealPowerTwist` (module `KPTwoCuspidalProduct`).

### The products

- `m : NormalizedTwoCocycle.MapData (blockLeviCocycle Δ.shape (fun i
  => K (Δ.shape.size i)) H c) (G Δ.degree) (MonoidHom.id (rootsOfUnity
  n F)) (Δ.shape.leviEmbedding F)`: a comparison of the block cocycle
  with the pullback of `G Δ.degree` along the block diagonal
  embedding, identical on the coefficients;
- `ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ`;
- `τ` and `τ'`, genuine smooth representations of `leviPreimage
  Δ.shape (G Δ.degree)` with coefficient inclusion
  `leviPreimageCoefficientInclusion Δ.shape (G Δ.degree)`, for the
  topology `(D Δ.degree).topology`, with
  `IsGenuineMetaplecticTensorProduct Δ.shape n (G Δ.degree) hn
  (D Δ.degree) ε (fun i => K (Δ.shape.size i)) H c m hA (fun i =>
  D (Δ.shape.size i)) Δ.length_pos Δ.factors ω τ` and the same with
  `Δ.factorsDown` and `τ'` (module `GenuineMetaplecticTensorProduct`).

In the predicate the block covers are
`twistedBlockCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c i`,
which is `(K (Δ.shape.size i)).pointwiseMul (determinantTwist H c)`,
that is `G Δ.rank` by definition, since every block of `Δ.shape` has
size `Δ.rank`; so `Δ.factors` and `Δ.factorsDown` are families of block
representations of the right types. The argument `Δ.length_pos` is the
positivity of `Δ.shape.length`, which is `Δ.length` by definition.

The products are `P := (kpNormalizedInduction (G Δ.degree)
(D Δ.degree) hn ε Δ.shape).obj τ` and `P'`, the same for `τ'` (module
`GenuineParabolicFunctors`), genuine smooth representations of
`G Δ.degree`.

## Conclusion

For all data as above, the conjunction of:

1. there is a genuine representation `Z` of `G Δ.degree` with
   `IsIrreducibleSocle P.obj.representation Z.obj.representation`,
   `HasJordanHolderMultiplicity P.obj.obj Z.obj.obj 1` and
   `IsIrreducibleHead P'.obj.representation Z.obj.representation`;
2. there is a genuine representation `L` of `G Δ.degree` with
   `IsIrreducibleHead P.obj.representation L.obj.representation`,
   `HasJordanHolderMultiplicity P.obj.obj L.obj.obj 1` and
   `IsIrreducibleSocle P'.obj.representation L.obj.representation`.

The relations are the Library's. `Classification.IsIrreducibleSocle ρ π`
(module `Langlands.Representation.Classification.ConstituentRelations`)
says that \(\pi\) is irreducible, that some injective intertwiner
\(\pi\to\rho\) exists, and that every injective intertwiner from an
irreducible representation (on a space in the same universe) into
\(\rho\) has the same image: \(\pi\) is the unique irreducible
subrepresentation, that is, the socle of \(\rho\) is irreducible and
isomorphic to \(\pi\). `Classification.IsIrreducibleHead ρ π` says
dually that \(\pi\) is irreducible, that some surjective intertwiner
\(\rho\to\pi\) exists, and that every surjective intertwiner from
\(\rho\) onto an irreducible representation has the same kernel: the
cosocle of \(\rho\) is irreducible and isomorphic to \(\pi\).
`HasJordanHolderMultiplicity A τ 1` (module
`Langlands.Representation.Filtration.MultiplicityStatement`) says that
`A` has a composition series (a finite filtration with simple graded
pieces) in which exactly one factor is isomorphic to `τ`; in particular
`A` has finite length.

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
of the covered Levi in `IsGenuineMetaplecticTensorProduct`, namely
`twistedBlockCocycle`, are the covers `G r₀` themselves, as in Kaplan,
Lapid and Zou, §4.2 (printed p. 1064, PDF p. 24), where the blocks of
\(G_\beta\) are the covers \(G_{r_i}\) with the same parameter.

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
the printed page minus 1040. Definition 7.1 and the first part of
Proposition 7.2 (p. 1082) read:

> A segment is a set of the form
> \([a,b]_\rho=\{\rho\nu_\rho^{a},\rho\nu_\rho^{a+1},\dots,\rho\nu_\rho^{b}\}\)
> where \(\rho\) is an irreducible cuspidal representation of
> \(G_{r_0}\), \(r_0>0\) and \(a,b\) are integers such that
> \(a\le b\). […] For any compatible character \(\omega\) of
> \(Z(G_{\deg\Delta})\) let
> \(\Pi(\Delta)_\omega=(\rho\nu_\rho^{a}\times\rho\nu_\rho^{a+1}\times\dots\times\rho\nu_\rho^{b})_\omega\),
> \(\overleftarrow{\Pi}(\Delta)_\omega=(\rho\nu_\rho^{b}\times\rho\nu_\rho^{b-1}\times\dots\times\rho\nu_\rho^{a})_\omega\in\mathcal M_\omega(G_{\deg\Delta})\).
>
> Proposition 7.2. The representations
> \(Z(\Delta)_\omega:=\operatorname{soc}(\Pi(\Delta)_\omega)\) and
> \(L(\Delta)_\omega:=\operatorname{cos}(\Pi(\Delta)_\omega)\) are
> irreducible and occur with multiplicity one in
> \(\mathrm{JH}(\Pi(\Delta)_\omega)\). They satisfy the following
> properties.
> \(L(\Delta)_\omega=\operatorname{soc}(\overleftarrow{\Pi}(\Delta)_\omega)\)
> and \(Z(\Delta)_\omega=\operatorname{cos}(\overleftarrow{\Pi}(\Delta)_\omega)\), […]

The correspondence is as follows.

- *The segment.* `KPSegment` records a presentation of the set
  \([a,b]_\rho\): the representation \(\rho\), the exponent, \(a\) and
  the number \(b-a+1\) of integer positions. Irreducibility of \(\rho\) is
  `Δ.base.obj.IsIrreducible`; genuineness is built into
  `GenuineSmoothRep` (p. 1063); cuspidality (§5.4, p. 1070) is the
  vanishing of all proper Jacquet modules, expressed by
  `IsKPQuasicuspidal` as explained on the page of the module
  `KPTwoCuspidalProduct`. The representations in the paper are smooth
  (§2, p. 1044).
- *\(\nu_\rho\).* After Proposition 6.10 (p. 1081) Kaplan, Lapid and
  Zou write \(\nu_\rho=\nu^{s}\) for some \(s>0\) such that
  \((\rho\times\rho\nu^{s})_\omega\) is reducible, and in §7.1
  (p. 1082), after Proposition 7.2, they prove that this \(s\) is the
  unique positive reducibility point \(s_\rho\) of Proposition 6.10
  (2). The statement assumes `IsKPReducibilityExponent` for
  `Δ.exponent`, the property of \(s_\rho\) in Proposition 6.10 (2), as
  explained on the page of the module `KPSegment`. So the statement
  concerns \(\nu_\rho=\nu^{s_\rho}\), which is the meaning of
  \(\nu_\rho\) once the uniqueness is known. It does not cover the
  intermediate use in the source, where Proposition 7.2 is applied to
  some \(s>0\) with \((\rho\times\rho\nu^{s})_\omega\) reducible before
  uniqueness is proved.
- *The products.* By §5.2 (p. 1069),
  \((\pi_1\times\dots\times\pi_k)_\omega\) is \(i_\beta\) of the
  metaplectic tensor product \((\pi_1\otimes\dots\otimes\pi_k)_\omega\)
  of (4.8) (p. 1066), for a composition \(\beta\) and a genuine
  character \(\omega\) of \(Z(G_r)\) compatible with the central
  characters of the \(\pi_i\) (Remark 4.8, p. 1065). Here
  \(\beta=(r_0,\dots,r_0)\) is `Δ.shape`, the sequences are
  `Δ.factors` and `Δ.factorsDown`, and \(i_\beta\) is
  `kpNormalizedInduction`. The page of the module
  `GenuineMetaplecticTensorProduct` shows that the tensor product (4.8)
  satisfies `IsGenuineMetaplecticTensorProduct` with \(e=n\), and gives
  a derived argument (not formalized) that for Kazhdan–Patterson covers
  and irreducible blocks the predicate determines \(\tau\) up to
  isomorphism. So `P` and `P'` are \(\Pi(\Delta)_\omega\) and
  \(\overleftarrow{\Pi}(\Delta)_\omega\) up to isomorphism; the
  conclusion is invariant under isomorphism of `P` and `P'`.
  The statement quantifies over all characters \(\omega\) of the
  centre, where the source takes the compatible ones; if no `τ` or no
  `τ'` satisfies the predicate for some \(\omega\), the statement says
  nothing about that \(\omega\). The page of the module
  `GenuineMetaplecticTensorProduct` explains how the predicate relates
  to compatibility.
- *Socle, cosocle, multiplicity.* "\(Z(\Delta)_\omega\) is irreducible"
  together with \(Z(\Delta)_\omega=\operatorname{soc}(\Pi(\Delta)_\omega)\)
  says that \(\Pi(\Delta)_\omega\) has a unique irreducible
  subrepresentation, which is `IsIrreducibleSocle P Z`. Likewise
  \(L(\Delta)_\omega=\operatorname{cos}(\Pi(\Delta)_\omega)\)
  irreducible is `IsIrreducibleHead P L`,
  \(L(\Delta)_\omega=\operatorname{soc}(\overleftarrow{\Pi}(\Delta)_\omega)\)
  is `IsIrreducibleSocle P' L`, and
  \(Z(\Delta)_\omega=\operatorname{cos}(\overleftarrow{\Pi}(\Delta)_\omega)\)
  is `IsIrreducibleHead P' Z`. Multiplicity one in
  \(\mathrm{JH}(\Pi(\Delta)_\omega)\) is
  `HasJordanHolderMultiplicity P Z 1` and `… P L 1`. The notation
  \(\mathrm{JH}(\Pi(\Delta)_\omega)\) presupposes that
  \(\Pi(\Delta)_\omega\) has finite length; in the Lean relation the
  existence of a composition series is part of the conclusion. The statement uses one `Z` for both relations of part
  1, and one `L` for both relations of part 2, as the source identifies
  them.

### What the statement does not assert

- It does not assert that a comparison `m`, a character \(\omega\) or
  products `τ`, `τ'` exist; the page of the module `KPSegment` and the
  page of the module `GenuineMetaplecticTensorProduct` discuss
  existence in the source.
- It does not assert that `IsKPReducibilityExponent` holds for some
  exponent; that is part (2) of Proposition 6.10.
- The remaining assertions of Proposition 7.2 are not part of this
  statement: the contragredient identities
  \(\Pi(\Delta)_\omega^\vee=\overleftarrow{\Pi}(\Delta^\vee)_{\omega^{-1}}\),
  \(Z(\Delta)_\omega^\vee=Z(\Delta^\vee)_{\omega^{-1}}\) and
  \(L(\Delta)_\omega^\vee=L(\Delta^\vee)_{\omega^{-1}}\) (no
  contragredient of genuine representations is formalized here), the
  Jacquet modules of \(Z(\Delta)_\omega\) and \(L(\Delta)_\omega\), and
  the essential square integrability of \(L(\Delta)_\omega\).

### Generality

The statement is made only for the Kazhdan–Patterson covers described
above. The base is required to be irreducible and quasicuspidal;
smoothness is part of the genuine smooth category, and admissibility is
not assumed. The comparison `m` is arbitrary; two comparisons differ by
a homomorphism from the block diagonal group to \(\mu_n(F)\), which is
trivial on the determinant-power subgroup, as explained on the page of
`GenuineMetaplecticTensorProduct`.

## Proof in the source

Kaplan, Lapid and Zou write "As in the linear case we have" before
Proposition 7.2, and say at the beginning of §7 (p. 1082) that the
argument of the section follows Lapid and Mínguez, Appendix A, and the
references there, using Casselman's criterion for square-integrability
and repeated application of their Corollary 5.5 and Lemma 5.8
(Corollary 5.9 in the simplest case); they only sketch it. The
Library states the linear analogues of the socle and cosocle assertions
in the module
`Langlands.Representation.Classification.SegmentConstituentStatement`,
after Zelevinsky, *Induced representations of reductive p-adic groups
II*, §§3.1 and 9.1.

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659): the convention
that representations are smooth, §2, printed p. 1044 (PDF p. 4); §4
and §4.1, the Hilbert symbol and the covers \(\sigma^{(c)}\), printed
p. 1061 (PDF p. 21); Lemma 4.1 and (4.3a), printed p. 1062 (PDF
p. 22); genuine representations, printed p. 1063 (PDF p. 23); §4.2,
printed p. 1064 (PDF p. 24); Remark 4.8, printed p. 1065 (PDF p. 25);
(4.8), printed p. 1066 (PDF p. 26); the normalized Jacquet functor,
§5.1, printed pp. 1067–1068 (PDF pp. 27–28); the Bernstein–Zelevinsky
product, §5.2, printed p. 1069 (PDF p. 29); cuspidality, §5.4, printed p. 1070
(PDF p. 30); Proposition 6.10 and the choice of \(\nu_\rho\), printed
p. 1081 (PDF p. 41); §7, Definition 7.1 and Proposition 7.2, printed
p. 1082 (PDF p. 42).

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

Lapid and Mínguez, *On parabolic induction on inner forms of the
general linear group over a non-archimedean local field*, Selecta
Math. (N.S.) 22 (2016), 2347–2400,
[doi:10.1007/s00029-016-0281-7](https://doi.org/10.1007/s00029-016-0281-7):
Appendix A.

Zelevinsky, *Induced representations of reductive p-adic groups. II.
On irreducible representations of GL(n)*, Ann. Sci. École Norm. Sup.
(4) 13 (1980), 165–210: §§3.1 and 9.1.
