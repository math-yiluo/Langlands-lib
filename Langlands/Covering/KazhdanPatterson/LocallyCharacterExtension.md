# Extension of a locally-χ representation across a commuting abelian subgroup

This module formalizes parts (1) and (2) of Lemma 3.4 of Kaplan, Lapid
and Zou (see Sources). Let \(G\) be a group and \(Z\), \(H\) subgroups
with \(Z\le\) `Subgroup.centralizer H` (`hZH`) and
\(Z\le\) `Subgroup.centralizer Z` (`hZZ`, so \(Z\) is commutative). Let
\(k\) be a field of characteristic zero, \(V\) a \(k\)-vector space,
\(\chi\colon Z\to k^\times\) a character and \(\rho\) a representation of
\(H\) on \(V\) that is locally-\(\chi\) on \(Z\cap H\): each vector is
killed by some power of \(\rho(z)-\chi(z)\), the same power for all
\(z\in Z\cap H\) (`hρ`). Let \(d\neq0\) (`hd`) be a natural number with
\(z^d\in H\) for every \(z\in Z\) (`hdH`). Then \(\rho\) has a unique
extension \(\rho[\chi]\) to a representation of \(Z\sqcup H=ZH\) on
\(V\) that is locally-\(\chi\) on \(Z\); in it \(z\in Z\) acts by
\[
\rho[\chi](z)=\chi(z)\,\bigl(\chi(z^d)^{-1}\rho(z^d)\bigr)^{1/d},
\]
the root being the unipotent root of the module
`Langlands.Covering.KazhdanPatterson.LocallyUnipotentRoot`.
Restriction to \(H\) is a bijection on intertwining maps, and changing
\(\chi\) away from \(Z\cap H\) twists the extension by a character. The
first section constructs extensions by commuting operators over a
commutative ring and assumes only `hZH`; the later sections state their
hypotheses as they are added.

## Extensions by commuting operators

In this section \(k\) is a commutative ring, \(V\) a \(k\)-module,
\(\sigma\colon Z\to\operatorname{End}_k V\) a monoid homomorphism and
\(\rho\) a representation of \(H\) on \(V\). Only `hZH` is assumed.

- `CommutingCompatible Z H σ ρ`: every \(\sigma(z)\) commutes with every
  \(\rho(h)\), and \(\sigma(z)=\rho(z)\) for \(z\in Z\cap H\).
- `commutingExtension`, under this hypothesis, is the representation of
  \(Z\sqcup H\) on \(V\) in which \(zh\) acts by \(\sigma(z)\rho(h)\)
  (`commutingExtension_product`). It descends the homomorphism
  \((z,h)\mapsto\sigma(z)\rho(h)\) from \(Z\times H\) to the units of
  \(\operatorname{End}_k V\) (Mathlib's `MonoidHom.noncommCoprod`)
  through the surjective product map `commutingProductHom` of the module
  `Langlands.Covering.KazhdanPatterson.CentralCharacterExtension`. A pair
  \((z,h)\) with \(zh=1\) has \(z=h^{-1}\in H\), and then
  \(\sigma(z)\rho(h)=\rho(z)\rho(z^{-1})=1\).
- `commutingExtension_inclusion_right` and
  `commutingExtension_inclusion_left`: the restrictions to \(H\) and
  \(Z\) are \(\rho\) and \(\sigma\). `eq_commutingExtension`: a
  representation of \(Z\sqcup H\) on \(V\) with these two restrictions is
  the extension.
- For a second pair \(\sigma'\), \(\rho'\) on a \(k\)-module \(W\),
  compatible in the same sense, `commutingExtensionMap` turns an
  \(H\)-intertwining map \(f\colon\rho\to\rho'\) with
  \(f\circ\sigma(z)=\sigma'(z)\circ f\) for all \(z\) into an intertwining
  map of the extensions, and `commutingRestrictionMap` turns an
  intertwining map of the extensions into an \(H\)-intertwining map. Both
  keep the underlying linear map.
- `pow_relIndex_sup_mem`: for \(z\in Z\),
  \(z^{n}\in H\) with \(n\) the relative index `H.relIndex (Z ⊔ H)`.
  Since \(Z\) centralizes \(H\), \(H\) is normal in \(Z\sqcup H\), and
  Mathlib's `Subgroup.pow_index_mem` applies in \(Z\sqcup H\). When \(H\)
  has finite index in \(Z\sqcup H\), the index is nonzero and serves as
  the exponent \(d\) below.
- `isSmooth_commutingExtension`: if \(G\) is a topological group, \(H\)
  is open in \(G\) and \(\rho\) is smooth (`IsSmooth`), the extension is
  smooth. An open subgroup of \(H\) fixing a vector is open in \(G\), and
  its trace on \(Z\sqcup H\) fixes the same vector.

## Locally-χ representations

From here on \(k\) is a field.

- `IsLocallyCharacter π j χ`, for a representation \(\pi\) of a group
  \(K\), a homomorphism \(j\colon Y\to K\) and a character
  \(\chi\colon Y\to k^\times\), means: for every \(v\in V\) there is
  \(m\) with \((\pi(j(y))-\chi(y))^m v=0\) for all \(y\in Y\). The
  exponent depends on \(v\) but not on \(y\).
  `isLocallyCharacter_subtype_center_iff`: for \(j\) the inclusion of the
  center of \(K\), this says that every vector lies in the Library's
  `generalizedCentralCharacterSpace π χ` (module
  `Langlands.Representation.Exponents.Central`).
- `inv_smul_sub_one_pow_apply` and `smul_sub_pow_apply` convert between
  \((X-c)^m v=0\) and \((c^{-1}X-1)^m v=0\) for a nonzero scalar \(c\),
  and from \((U-1)^m v=0\) to \((cU-c)^m v=0\).
- `LocallyCharacterCompatible Z H χ ρ`: for every \(v\) there is \(m\)
  with \((\rho(z)-\chi(z))^m v=0\) for all \(z\in Z\cap H\). This is
  local \(\psi\)-ness of \(\rho\) for the restriction \(\psi\) of
  \(\chi\) to \(Z\cap H\). `LocallyCharacterCompatible.congr`: it only
  involves the values of \(\chi\) on \(Z\cap H\).
  `LocallyCharacterCompatible.of_centralCharacterCompatible`: it holds
  with \(m=1\) when \(Z\cap H\) acts through \(\chi\)
  (`CentralCharacterCompatible`).
- `normalizedAction Z H χ ρ z hz` is \(\chi(z)^{-1}\rho(z)\) for
  \(z\in Z\cap H\); `normalizedAction_one`, `normalizedAction_mul` and
  `normalizedAction_pow` give its multiplicativity.
  `LocallyCharacterCompatible.exists_normalizedAction`: under `hρ`, for
  each \(v\) one exponent \(m\) has
  \((\chi(z)^{-1}\rho(z)-1)^m v=0\) for all \(z\in Z\cap H\); in
  particular each \(\chi(z)^{-1}\rho(z)\) is locally unipotent
  (`LocallyCharacterCompatible.isLocallyUnipotent`).
- `locallyCharacterCompatible_of_isLocallyCharacter`: the restriction to
  \(H\) of a representation of \(Z\sqcup H\) that is locally-\(\chi\) on
  \(Z\) (along the inclusion of \(Z\)) is locally-\(\chi\) on \(Z\cap H\).
- With \(k\) of characteristic zero, `unipotentRoot_congr` says that
  equal locally unipotent endomorphisms have equal roots, and
  `unipotentRoot_eq_one` that the root of the identity is the identity
  (for \(d\neq0\)).

## The extension

Assume `hZH`, `hZZ`, `hdH` and `hρ` as in the introduction.

- `rootBase Z H hdH χ ρ z` is \(\chi(z^d)^{-1}\rho(z^d)\), the operator
  of formula (3.6) of the source. `isLocallyUnipotent_rootBase`: it is
  locally unipotent. `rootBase_one`: it is \(1\) at \(z=1\).
  `rootBase_mul`: it is multiplicative, since
  \((z_1z_2)^d=z_1^dz_2^d\) in the commutative group \(Z\)
  (`commute_of_le_centralizer_self`). Hence `commute_rootBase`: the
  operators \(\chi(z^d)^{-1}\rho(z^d)\) commute with each other.
  `commute_representation_rootBase`: they commute with \(\rho(H)\),
  because \(z^d\in Z\) centralizes \(H\).
- From here on \(k\) has characteristic zero. `unipotentPart z` is the
  unipotent \(d\)-th root \((\chi(z^d)^{-1}\rho(z^d))^{1/d}\).
  `unipotentPart_one` (using `hd`) and `unipotentPart_mul` (using `hd`
  and `hZZ`, through `unipotentRoot_mul` of the root module) show that
  `locallyCharacterAction`, \(z\mapsto\chi(z)\,\)`unipotentPart z`, is a
  monoid homomorphism \(Z\to\operatorname{End}_k V\);
  `locallyCharacterAction_apply` unfolds it.
- `commutingCompatible_locallyCharacterAction`: this action is
  compatible with \(\rho\). Each value commutes with \(\rho(H)\) by
  `commute_unipotentRoot`. For \(z\in Z\cap H\), the locally unipotent
  \(S=\chi(z)^{-1}\rho(z)\) satisfies
  \(S^d=\chi(z^d)^{-1}\rho(z^d)\), so the uniqueness of roots
  (`eq_unipotentRoot`) gives \(S=\)`unipotentPart z` and
  \(\chi(z)S=\rho(z)\).
- `locallyCharacterExtension Z H hZH hZZ hd hdH χ ρ hρ` is the resulting
  `commutingExtension`, the representation \(\rho[\chi]\) of
  \(Z\sqcup H\). `locallyCharacterExtension_inclusion_right`: its
  restriction to \(H\) is \(\rho\).
  `locallyCharacterExtension_inclusion_left` and
  `locallyCharacterExtension_product`: \(z\) acts by
  \(\chi(z)(\chi(z^d)^{-1}\rho(z^d))^{1/d}\) and \(zh\) by this operator
  times \(\rho(h)\).
- `isLocallyCharacter_locallyCharacterExtension`: \(\rho[\chi]\) is
  locally-\(\chi\) on \(Z\). If \(m\) is the common exponent of
  `exists_normalizedAction` for \(v\), then
  \((\chi(z^d)^{-1}\rho(z^d)-1)^m v=0\), hence
  \((\)`unipotentPart z`\(-1)^m v=0\) by
  `unipotentRoot_sub_one_pow_apply`, hence
  \((\rho[\chi](z)-\chi(z))^m v=0\), with the same \(m\) for all
  \(z\in Z\).
- `eq_locallyCharacterExtension` (uniqueness): a representation \(\pi\)
  of \(Z\sqcup H\) on \(V\) with restriction \(\rho\) to \(H\) that is
  locally-\(\chi\) on \(Z\) equals \(\rho[\chi]\). For \(z\in Z\), the
  operator \(S=\chi(z)^{-1}\pi(z)\) is locally unipotent and
  \(S^d=\chi(z^d)^{-1}\rho(z^d)\), so \(S=\)`unipotentPart z` by
  `eq_unipotentRoot`; then `eq_commutingExtension` applies.
- `eq_locallyCharacterExtension_restriction`: every representation of
  \(Z\sqcup H\) on \(V\) that is locally-\(\chi\) on \(Z\) is the
  extension of its restriction to \(H\).
- `locallyCharacterExtension_eq_of_exponent`: the extension built from a
  second exponent \(d'\neq0\) with \(z^{d'}\in H\) for all \(z\in Z\) is
  the same representation.
- `centralCharacterExtension_eq_locallyCharacterExtension`: when
  \(Z\cap H\) acts on \(V\) through \(\chi\), the extension equals the
  module `CentralCharacterExtension`'s `centralCharacterExtension`, in
  which \(Z\) acts by the scalars \(\chi(z)\).

## Intertwining maps

Let \(\rho'\) be a second representation of \(H\), on a \(k\)-vector
space \(W\), locally-\(\chi\) on \(Z\cap H\) (`hρ'`), with the same
hypotheses as above.

- `locallyCharacterExtensionMap`: an \(H\)-intertwining map
  \(f\colon\rho\to\rho'\) intertwines \(\rho[\chi]\) and \(\rho'[\chi]\).
  It satisfies \(f\circ\chi(z^d)^{-1}\rho(z^d)
  =\chi(z^d)^{-1}\rho'(z^d)\circ f\), so it intertwines the roots by
  `unipotentRoot_naturality`.
- `locallyCharacterRestrictionMap`: an intertwining map of the extensions
  intertwines \(\rho\) and \(\rho'\).
- `locallyCharacterExtensionMap_apply` and
  `locallyCharacterRestrictionMap_apply`: both keep the underlying map.
  `locallyCharacterHomEquiv` is the resulting bijection
  \(\operatorname{Hom}_{Z\sqcup H}(\rho[\chi],\rho'[\chi])\simeq
  \operatorname{Hom}_H(\rho,\rho')\).

## Changing the character

`locallyCharacterExtension_twist` (part (2) of the lemma): let
\(\chi'\colon Z\to k^\times\) be a second character with
\(\chi'(z)=\chi(z)\) for \(z\in Z\cap H\) (`hχ`), so that \(\rho\) is
also locally-\(\chi'\) on \(Z\cap H\). Then for \(z\in Z\) and
\(h\in H\),
\[
\rho[\chi'](zh)=\chi'(z)\chi(z)^{-1}\,\rho[\chi](zh).
\]
The operators \(\chi(z^d)^{-1}\rho(z^d)\) and
\(\chi'(z^d)^{-1}\rho(z^d)\) agree because \(z^d\in Z\cap H\), so the two
extensions differ only in the scalar factor.

## Smoothness and genuine representations

`isSmooth_locallyCharacterExtension`: for a topological group \(G\),
with \(H\) open in \(G\) and \(\rho\) smooth, \(\rho[\chi]\) is smooth
(by `isSmooth_commutingExtension`).

`genuineLocallyCharacterExtension` applies this to complex genuine
smooth representations in the sense of `GenuineSmoothRep`. Its inputs
are `hZH`, `hZZ`, `hd`, `hdH`, a commutative group \(A\), a homomorphism
\(\iota\colon A\to G\) with image in \(H\), a faithful character
\(\varepsilon\) of \(A\) (`FaithfulCoefficientCharacter`), the openness
of \(H\), a character \(\chi\colon Z\to\mathbb C^\times\), and a genuine
smooth representation \(\tau\) of \(H\) for the coefficient map
\(\iota\) and the character \(\varepsilon\) that is locally-\(\chi\) on
\(Z\cap H\). The result is the genuine smooth representation
\(\tau[\chi]\) of \(Z\sqcup H\) on the same space, for the same
coefficient map and character: \(\iota(a)\) lies in \(H\) and still acts
by \(\varepsilon(a)\).

## Sources

Kaplan, Lapid and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a
non-archimedean local field*, Representation Theory 27 (2023),
1041–1087, [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659).

- §2, printed p. 1044 (PDF p. 4): for an abelian \(\ell\)-group \(A\)
  and a character \(\chi\), a representation \(\pi\) of \(A\) is
  locally-\(\chi\) if for every \(v\) there is \(m\ge0\) with
  \((\pi(a)-\chi(a))^m v=0\) for all \(a\in A\). For an abelian normal
  subgroup \(A\) of \(G\), local \(\chi\)-ness of a representation of
  \(G\) is defined through the \(G\)-conjugates of \(\chi\); for central
  \(A\), as here, these conjugates are \(\chi\) itself.
- §3.1, printed p. 1045 (PDF p. 5): \(G\) is an \(\ell\)-group and \(H\)
  a normal subgroup of finite index, with \(\Gamma=G/H\).
- Lemma 3.4, printed p. 1047 (PDF p. 7): assume \(G=HL\) with
  \(L\le Z(G)\), and let \(\psi\) be a character of \(L\cap H\).
  (1) For every extension \(\chi\) of \(\psi\) to \(L\), restriction to
  \(H\) is an isomorphism of categories from the locally-\(\chi\)
  representations of \(G\) to the locally-\(\psi\) representations of
  \(H\); every locally-\(\psi\) \(\tau\) has a unique locally-\(\chi\)
  extension \(\tau[\chi]\) on the same space; moreover
  \((\tau[\chi])^\vee=\tau^\vee[\chi^{-1}]\) (3.4). (2) If \(\chi'\) is
  another extension of \(\psi\), then \(\tau[\chi']=\tau[\chi]\cdot\mu\)
  with \(\mu=\chi'\chi^{-1}\), viewed as a character of
  \(\Gamma\simeq L/(L\cap H)\). The proof defines (3.6)
  \(\tau[\chi](a)=\chi(a)(\psi(a^d)^{-1}\tau(a^d))^{1/d}\) for
  \(a\in L\), where \(d\neq0\) is such that \(a^d\in H\), states that
  \(\tau[\chi]\) is well defined and the unique locally-\(\chi\)
  extension, and that
  \(\operatorname{Hom}_G(\tau[\chi],\tau'[\chi])=\operatorname{Hom}_H(\tau,\tau')\).

Correspondence and differences:

- The module writes \(Z\), \(\rho\) for \(L\), \(\tau\), and
  \(Z\sqcup H\) for \(G=HL\). In \(G=HL\), \(L\le Z(G)\) holds exactly
  when \(L\) commutes with \(H\) and with itself, which are `hZH` and
  `hZZ`; this equivalence is derived here, not stated in Lean. Normality
  and finite index of \(H\) are not assumed; instead the module assumes a
  single exponent \(d\neq0\) with \(z^d\in H\) for all \(z\in Z\), which
  `pow_relIndex_sup_mem` provides when the index is finite. The source
  chooses \(d\) depending on \(a\); by
  `locallyCharacterExtension_eq_of_exponent` the choice of a uniform
  \(d\) does not affect the result.
- The character \(\psi\) of \(L\cap H\) does not appear separately: the
  module uses the restriction of \(\chi\) to \(Z\cap H\), and part (2)
  is stated for two characters of \(Z\) agreeing on \(Z\cap H\). The
  twist is stated pointwise on products \(zh\), with the scalar
  \(\chi'(z)\chi(z)^{-1}\); the module does not define \(\mu\) as a
  character of \(Z\sqcup H\).
- The coefficients form any field of characteristic zero; the source
  works with complex smooth representations of \(\ell\)-groups. The
  algebraic statements carry no topology; smoothness is
  `isSmooth_locallyCharacterExtension`, with \(H\) open, and
  `genuineLocallyCharacterExtension` treats genuine representations.
- The isomorphism of categories is given through its parts: the
  extension of objects with its uniqueness
  (`eq_locallyCharacterExtension`), the description of every
  locally-\(\chi\) representation as an extension
  (`eq_locallyCharacterExtension_restriction`,
  `locallyCharacterCompatible_of_isLocallyCharacter`), and the bijection
  on intertwining maps (`locallyCharacterHomEquiv`). The functor itself
  is not stated. The contragredient formula (3.4) and parts (3) and (4)
  of the lemma are not formalized here.
- The source calls the well-definedness and uniqueness "easy to see";
  the arguments above (compatibility on \(Z\cap H\), the uniform
  exponent, uniqueness by roots) are derived here from the uniqueness of
  unipotent roots.
