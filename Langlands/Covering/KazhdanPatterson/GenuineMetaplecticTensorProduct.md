# The metaplectic tensor product as a predicate

This module defines, for genuine smooth representations \(\pi_i\) of
the covered blocks of a standard Levi subgroup and a character
\(\omega\) of the centre of the ambient cover, the predicate
`IsGenuineMetaplecticTensorProduct π ω τ` on a genuine smooth
representation \(\tau\) of the covered Levi. It says that \(\tau\) is
irreducible, that the centre of the ambient cover acts on \(\tau\)
through \(\omega\), and that some intertwiner from the tensor product
of the restrictions of the \(\pi_i\) to their determinant-power
subgroups into the restriction of \(\tau\) to the determinant-power
subgroup of the covered Levi is nonzero. These are properties of the
metaplectic tensor product of Mezo and of Kaplan, Lapid and Zou (see
*Sources*). The module also proves that the predicate depends only on
the isomorphism class of \(\tau\). It does not state that a
representation with the property exists or that it is unique.

## Setting

All declarations take the following inputs.

- \(F\) is a nonarchimedean local field (`[Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]`), \(A\) a
  commutative group, \(r\) a natural number and `B : BlockShape r` a
  block shape with blocks of sizes \(r_i\) (`B.size i`).
- `e : ℕ` with `he : (e : F) ≠ 0`, and `hexp : ∀ a : A, a ^ e = 1`.
- `σ : CentralTwoCocycle (GeneralLinear r F) A`, a central two-cocycle
  on \(\mathrm{GL}_r(F)\) with values in \(A\), and
  `D : LocalSplitData (projection σ)`, an open local splitting of its
  extension, whose topology `D.topology` the extension carries.
- `ε : FaithfulCoefficientCharacter A`, an injective character of
  \(A\); genuine representations are those on which every \(a\in A\)
  acts by \(\varepsilon(a)\).
- Block cocycles `κ i` on \(\mathrm{GL}_{r_i}(F)\), a homomorphism
  `H : Fˣ →* Fˣ →* A` and an integer `c`. The twisted block cocycle
  `twistedBlockCocycle B κ H c i` is `κ i` multiplied by
  \(H(\det g,\det h)^{c}\).
- `m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
  (MonoidHom.id A) (B.leviEmbedding F)`: a comparison of the block
  cocycle `blockLeviCocycle B κ H c` (module `BlockCocycle`) with the
  pullback of `σ` along the block diagonal embedding, identical on
  coefficients. It consists of a cochain whose coboundary is the ratio
  of the two cocycles.
- `Dᵢ i : LocalSplitData (projection (twistedBlockCocycle B κ H c i))`,
  open local splittings of the twisted block covers, and
  `hB : 0 < B.length`.

The covered Levi \(\widetilde M\) is `leviPreimage B σ`, the full
preimage of the block diagonal subgroup, and \(\widetilde M^{e}\) is
`coveredLeviPowerSubgroup B e σ`, the subgroup of its elements whose
block determinants are \(e\)-th powers. In the \(i\)-th twisted block
cover, `powerFactorPreimage B e κ H c i` is the preimage of
\(\{g\in\mathrm{GL}_{r_i}(F)\mid \det g\in F^{\times e}\}\).

## Restrictions and the tensor of the blocks

- `blockPowerRestriction B e ε κ H c Dᵢ i` restricts genuine smooth
  representations of the \(i\)-th twisted block cover to
  `powerFactorPreimage B e κ H c i`, with the coefficient inclusion
  `powerFactorCoefficientInclusion` and the same character
  \(\varepsilon\). It is the Library's
  `GenuineSmoothRep.restrictSubgroupFunctor`.
- `coveredLeviPowerRestriction B e σ D ε` restricts genuine smooth
  representations of \(\widetilde M\) (coefficient inclusion
  `leviPreimageCoefficientInclusion B σ`) to \(\widetilde M^{e}\)
  (coefficient inclusion `coveredLeviPowerCoefficientInclusion B e σ`),
  by the same functor.
- `coveredLeviBlockPowerTensor … π`, for a family `π i` of genuine
  smooth representations of the twisted block covers, is the genuine
  smooth representation `coveredLeviPowerTensor` (module
  `CoveredLeviCentralExtension`) of \(\widetilde M^{e}\) built from the
  restrictions `(blockPowerRestriction … i).obj (π i)`. By
  `coveredLeviPowerTensor_projection`, the image in
  \(\widetilde M^{e}\) of a tuple \(x\) of elements of the block power
  preimages, under the central product map of
  `localAmbientPowerPresentation` (which uses `m` and `hexp`), acts by
  the external tensor product of the actions of the \(\pi_i\) on the
  coordinates \(x_i\).

## The predicate

`IsGenuineMetaplecticTensorProduct B e σ he D ε κ H c m hexp Dᵢ hB π ω τ`
takes the family `π`, a homomorphism
`ω : Subgroup.center σ.Extension →* ℂˣ` and a genuine smooth
representation `τ` of \(\widetilde M\). It is the conjunction of:

1. `τ.obj.IsIrreducible`: \(\tau\) is irreducible;
2. every \(z\) in the centre of the ambient extension, regarded as an
   element of \(\widetilde M\) by `center_le_leviPreimage`, acts on
   every vector \(v\) by \(\tau(z)v=\omega(z)v\);
3. there are a morphism
   \(f\) from `coveredLeviBlockPowerTensor … π` to the restriction
   `(coveredLeviPowerRestriction B e σ D ε).obj τ` and a vector \(x\)
   with \(f(x)\neq 0\).

The predicate does not assume that the \(\pi_i\) are irreducible, that
\(\omega\) is genuine, or that \(\omega\) is compatible with the
\(\pi_i\). Two consequences follow mathematically; the module proves
neither.

- Genuineness of \(\omega\): the coefficients are central, so (2) and
  the genuineness of a nonzero \(\tau\) give
  \(\omega(a)=\varepsilon(a)\) for every \(a\in A\).
- Compatibility on the image of \(f\) only. Write \(T\) for the action
  on `coveredLeviBlockPowerTensor … π`. If \(z\) lies in the centre of
  the ambient cover and in \(\widetilde M^{e}\), then
  \(f(T(z)v)=\tau(z)f(v)=\omega(z)f(v)\) for every vector \(v\) of the
  tensor. So \(z\) acts by \(\omega(z)\) on the image of \(f\),
  equivalently on the quotient of the tensor by the kernel of \(f\).
  It need not act by \(\omega(z)\) on the whole tensor. If the
  intersection of the centre with \(\widetilde M^{e}\) acts on the
  tensor by scalars, as it does in the source settings of Mezo and of
  Kaplan, Lapid and Zou described under *Sources*, then evaluating at
  a vector \(y\)
  with \(f(y)\neq0\) identifies each scalar with \(\omega(z)\). That is
  the compatibility of the whole tensor with \(\omega\), as in the
  Library's `CentralCharacterCompatible`.

Without the scalar condition the predicate can hold while
compatibility on the whole tensor fails, even for linear groups. Take
\(F=\mathbb Q_3\), \(e=1\), \(r=2\), \(B=(1,1)\), the trivial
coefficient group, trivial cocycles, comparison cochain and twist
\(H\), and the split local topologies; then every determinant-power
subgroup is the whole group. Let \(\pi_1=1\oplus|\cdot|_F\),
\(\pi_2=1\), \(\tau\) the trivial character of the diagonal torus and
\(\omega\) trivial. The projection of the tensor onto its trivial
summand is a nonzero \(f\), so the predicate holds, but
\(z=3I_2\) acts on the second summand by \(|3|_F=1/3\neq\omega(z)\).

`IsGenuineMetaplecticTensorProduct.of_iso`: if `τ ≅ τ'` and the
predicate holds for `τ`, it holds for `τ'`. Irreducibility transfers
by the Library's `SmoothRep.isIrreducible_of_iso`. For (2), a vector of
\(\tau'\) is the image under the isomorphism of its preimage, and the
isomorphism intertwines the actions and is linear. For (3), the given
morphism is composed with the image of the isomorphism under
`coveredLeviPowerRestriction`; the composite is nonzero at the same
vector because the isomorphism is injective (its inverse is a left
inverse).

## Sources

Mezo, *Metaplectic tensor products for irreducible representations*,
Pacific J. Math. 215 (2004), 85–96,
[doi:10.2140/pjm.2004.215.85](https://doi.org/10.2140/pjm.2004.215.85).
Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).
Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
Banks, Levy and Sepanski, *Block-compatible metaplectic cocycles*,
J. Reine Angew. Math. 507 (1999), 131–163,
[doi:10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131).

Neither source states the predicate as a definition. It is a
characterization extracted from their constructions, as follows.

**Mezo's construction.** In §4, printed pp. 88–92 (PDF pp. 5–9),
Mezo starts from genuine irreducible admissible representations
\(\rho_i\) of the covered blocks and a genuine character \(\omega\) of
the centre \(\widetilde Z\) of the cover, satisfying his compatibility
(4), p. 88: \(\rho_1(m_1)\cdots\rho_\ell(m_\ell)=\omega(m)\) for
\(m\in\widetilde Z\cap\widetilde M^{n}\). So in his setting these
elements act on the whole tensor product by the scalars \(\omega(m)\).
Step 1
(pp. 88–89) chooses an irreducible constituent \(\rho'_i\) of the
restriction of \(\rho_i\) to the power subgroup, which by his (5) is a
finite sum of conjugates of \(\rho'_i\), and forms
\(\otimes\rho'_i\) on \(\widetilde M^{n}\). Step 2 (p. 89) extends it
by \(\omega\) to \(\widetilde Z\widetilde M^{n}\) (the Library's
`coveredLeviCentralExtension`), Step 3 (pp. 89–92) extends further to
a subgroup \(\widetilde M_{\rho''}\) satisfying Mackey's criterion,
and Step 4 (p. 92, PDF p. 9) defines the metaplectic tensor product as
the irreducible induced representation
\(\operatorname{ind}_{\widetilde M_{\rho''}}^{\widetilde M}\rho''\).
This representation satisfies the three conditions above with \(e=n\):
it is irreducible by Step 4; \(\widetilde Z\) is central and acts
through \(\omega\) on \(\rho''\), hence on the induced representation;
and its restriction to \(\widetilde M^{n}\) contains \(\rho''\)
restricted there, hence \(\otimes\rho'_i\), which is a direct summand
of the tensor product of the restrictions of the \(\rho_i\). This
verification is derived here and is not a statement of the paper. On
pp. 92–94 (PDF pp. 9–11), Lemmas 4.2–4.4 and Corollary 4.5 show that
the class of the induced representation does not depend on the choices
in Steps 1 and 3. Lemma 5.1, printed p. 94 (PDF p. 11), shows that
twisting each \(\rho_i\) by a character trivial on its power subgroup
does not change the product; correspondingly, condition (3) sees the
\(\pi_i\) only through their restrictions to the power subgroups. The
Library's `exists_irreducible_coveredLeviCoinduction` (module
`MetaplecticTensorExistence`) formalizes Steps 2–4 for a given
representation of \(\widetilde M^{e}\).

Mezo's blocks \(\widetilde M_i\) are subgroups of the ambient cover.
Here the \(\pi_i\) are representations of the separate twisted block
covers, compared with the ambient cover through `m`, as on the page of
the module `CoveredLeviCentralExtension`. Two comparisons differ by a
homomorphism from the block diagonal group to \(A\); it factors through
the block determinants, and is trivial on blocks with determinants in
\(F^{\times e}\) because \(A\) has exponent dividing \(e\). So the
tensor in (3) does not depend on the choice of `m`; the module does not
prove this.

**Kaplan, Lapid and Zou.** In §4.2 they compare the Kazhdan–Patterson
cover \(G_\beta\) of the Levi with
\((G_{r_1}\times\cdots\times G_{r_k})/\Xi\). The pair
\((H_\beta,Z_\beta)\) of the preimages of the block power subgroup and
of the centre of the Levi is special (Lemma 4.3, printed p. 1064, PDF
p. 24), and the images of the \(H_{r_i}\) give an isomorphism
\(\iota_\beta\) of covering groups (printed p. 1065, PDF p. 25). The
metaplectic tensor product
\((\pi_1\otimes\cdots\otimes\pi_k)_\omega\) of (4.8), printed p. 1066
(PDF p. 26), is the image of \(\otimes\pi_i\) under the equivalence of
Corollary 4.7 (p. 1065), an instance of Proposition 3.19, printed
pp. 1058–1059 (PDF pp. 18–19): Lagrangian restriction to \(H\),
transport by \(\iota_\beta\), and Lagrangian induction. In their
setting each \(\pi_i\) lies in the category of representations with a
fixed genuine central character \(\omega_i\) of \(Z(G_{r_i})\), and
\(\omega\) is a character of the centre \(Z(G_r)\) of the cover of
\(\mathrm{GL}_r(F)\) that is compatible with
\((\omega_1,\dots,\omega_k)\) in the sense of Remark 4.8, p. 1065: by
(4.7), \(\omega\) agrees on \(Z_{r,\mathrm{sml}}\) with the product of
the restrictions of the \(\omega_i\) to the \(Z_{r_i,\mathrm{sml}}\),
where \(Z_{s,\mathrm{sml}}\) is the preimage in the cover of
\(\mathrm{GL}_s(F)\) of the scalars \(\lambda I_s\) with
\(\lambda\in F^{\times n}\).
So the elements of \(Z_{r,\mathrm{sml}}\) act on the whole tensor
product \(\pi_1\otimes\cdots\otimes\pi_k\) by the scalars given by
\(\omega\). The character
\(\omega\) is the restriction to \(Z(G_r)\) of the central character
of the product. KLZ allow \(\pi_i\) on Levi subgroups \(G_{\gamma_i}\) of the
blocks; the module treats the case in which each \(\pi_i\) is a
representation of the whole block cover, the case of Mezo. For
irreducible \(\pi_i\) the product is irreducible, since an equivalence
of categories preserves irreducibility. By Proposition 3.10 (3),
printed p. 1051 (PDF p. 11), the restriction of the product to
\(H_\beta\) contains its Lagrangian restriction, which is the
transport by \(\iota_\beta\) of a Lagrangian restriction of
\(\otimes\pi_i\), itself a summand of the restriction of
\(\otimes\pi_i\). So the KLZ product satisfies the three conditions,
with \(e=n\). This verification is derived here.

For Kazhdan–Patterson covers and irreducible \(\pi_i\) the conditions
also determine \(\tau\) up to isomorphism. This is a derived argument,
not stated in either source and not formalized here. By Proposition
3.10 (3) and (5) (p. 1051), the irreducible constituents of the
restriction of an irreducible \(\tau\) to \(H_\beta\) are the
Lagrangian restrictions \(\mathrm{LR}_{H_\beta,\psi'}\tau\), indexed
by the characters \(\psi'\) of \(Z_\beta\cap H_\beta\) consistent with
the central character of \(\tau\) on \(Z(G_\beta)\), and they form one
orbit under conjugation. Conjugation on \(H_\beta\) factors through
the base group, and the cross-block commutator factors of (4.3d),
printed p. 1062 (PDF p. 22), vanish on \(H_\beta\), so \(\iota_\beta\)
matches it with conjugation on the other side. Hence condition (3)
forces the restriction of \(\tau\) to contain every constituent of the
transported tensor. Two such \(\tau\) then share a constituent
\(\rho\) with central character \(\psi\), and each is
\(\mathrm{LI}_{H_\beta,\psi}\rho\) for its central character on
\(Z(G_\beta)\) (Proposition 3.10 (1), (3)). Both central characters
agree with \(\psi\) on \(Z(G_\beta)\cap H_\beta\) and with \(\omega\) on
\(Z(G_r)\), and \(Z(G_\beta)=Z(G_r)Z_{\beta,\mathrm{sml}}\) with
\(Z_{\beta,\mathrm{sml}}\le H_\beta\) by (4.3f), printed p. 1063 (PDF
p. 23). Remark 4.4 (p. 1064) records the related fact that twisting by
a character of \(G_\beta/H_\beta\) depends only on its restriction to
\(Z(G_r)\).

For a general cocycle `σ` the conditions do not determine \(\tau\).
For instance, let `σ`, the `κ i` and `H` be trivial, \(A=\mu_2\),
\(e=2\), \(F=\mathbb Q_p\) with \(p\) odd and \(B=(1,1)\), with
the zero cochain as `m`. The covered Levi is the commutative group
\(A\times(F^\times)^2\). If \(\eta\) is a nontrivial character of
\(F^\times/F^{\times 2}\), the genuine characters
\(\varepsilon\otimes\chi_1\otimes\chi_2\) and
\(\varepsilon\otimes\chi_1\eta\otimes\chi_2\eta^{-1}\) agree on
\(\widetilde M^{2}\) and on the scalar matrices, but they are not
isomorphic. With \(\omega\) the first character restricted to the
centre of the ambient cover \(A\times\mathrm{GL}_2(F)\), namely
\(A\) times the scalar matrices, both satisfy the predicate for
\(\pi_i=\varepsilon\otimes\chi_i\).

**The Kazhdan–Patterson case** is obtained from the following inputs.

- `A := rootsOfUnity n F` with `[NeZero n]` and
  `hζ : (primitiveRoots n F).Nonempty`, so that
  \(\mathrm{Card}(\mu_n(F))=n\); and `e := n`. Then `hexp` holds, and
  `he` holds because \(F\) contains a primitive \(n\)-th root of unity.
- `H`: the \(n\)-th order Hilbert symbol of \(F\) in the convention of
  Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed p. 38
  (PDF p. 5).
- `σ := kpPullbackCocycle σ₀ H c` and
  `D := nonarchimedeanKPSplitData hζ σ₀ H c S s hs`, with `σ₀` a cocycle
  on \(\mathrm{SL}_{r+1}(F)\) representing the extension attached to
  the symbol (in the Library's Steinberg convention, the one whose
  Steinberg symbol is the inverse of `H`) and `s` a homomorphic
  splitting of `σ₀` over an open subgroup `S`, lifting the inclusion
  (`hs`); the page of the module `GenuinePrincipalSeries` explains these
  inputs and why `kpPullbackCocycle σ₀ H c` represents the cover with
  parameter \(c\).
- `κ i := kpPullbackCocycle σ₀ᵢ H 0` with `σ₀ᵢ` the corresponding
  cocycle on \(\mathrm{SL}_{r_i+1}(F)\). Then
  `twistedBlockCocycle B κ H c i` agrees pointwise with
  `kpPullbackCocycle σ₀ᵢ H c`, the cover of \(\mathrm{GL}_{r_i}(F)\)
  with parameter \(c\), and `Dᵢ i` is an open local splitting of it,
  which exists by Kazhdan and Patterson, Proposition 0.1.2, printed
  p. 42 (PDF p. 9).
- `m`: a comparison exists because, by Kaplan, Lapid and Zou,
  Lemma 4.1 (2), (4.3a), printed p. 1062 (PDF p. 22), after Banks,
  Levy and Sepanski, Theorem 11, the restriction of the
  Kazhdan–Patterson cocycle to the Levi is
  \(\prod_i\sigma^{(c)}_{r_i}(g_i,g'_i)\cdot\prod_{i<j}(\det g_i,\det g'_j)_n^{c+1}(\det g_j,\det g'_i)_n^{c}\).
  Expanding \(H(\prod_i\det g_i,\prod_j\det g'_j)^c\) shows that
  `blockLeviCocycle B κ H c` has this form with the twisted block
  cocycles in place of the \(\sigma^{(c)}_{r_i}\). The Library's
  `BLSBlockFormulaStatement` states the corresponding pointwise
  identity for the cocycles `steinbergKPCocycle` and does not prove
  it; this module does not construct `m`.

If `σ₀`, the `σ₀ᵢ` and `H` are not related in this way, the cocycles
need not represent Kazhdan–Patterson covers.
