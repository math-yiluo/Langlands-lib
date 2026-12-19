# Actual root arrangements and heights for the centralizer descent

This file ties the abstract height data of
`Langlands.Endoscopy.Weighted.CentralizerDescent` to the groups of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3, pp. 142–144. There a point \(\eta\) of the twisted Levi coset
of finite order prime to \(p\) has connected centralizer \(G_\eta\), written
\(D\) (`CentralizerPoint` and `CentralizerModel` in
`Langlands.Endoscopy.Weighted.CentralizerModel`), and a Levi subgroup \(R\)
of \(D\) with \(T^*\subset R\subset M_\eta\) (`CentralizerLevi`). The
weights of §4.3 live in two real spaces: \(\mathfrak a_{\tilde M}\), from the
\(\theta\)-fixed central torus of \(M\), and
\(\mathfrak a_R=X_*(Z^0_R)^{\Gamma_F}\otimes\mathbb R\), from the central
torus of \(R\). Waldspurger notes that \(Z^{\theta,0}_M\subset Z^0_R\), which
gives \(\mathfrak a_{\tilde M}\subset\mathfrak a_R\). He extends the
quadratic form of \(\mathfrak a_{\tilde M}\) to \(\mathfrak a_R\) with the
same properties and fixes such an extension.

The file defines the root and torus data that realize these spaces inside one
Euclidean space `E`. It states the existence of height data built on the
actual groups (`CentralizerHeightStatement`) and does not prove it. It
proves that this statement, with the hypotheses of the descent formula,
gives the lemma of p. 143 for those heights
(`twistedWeight_eq_descentWeight_of_centralizerHeight`). The module
`Langlands.Endoscopy.Weighted.CentralizerArrangement` bundles the
hypotheses of that theorem on the root realizations (root systems, Levi
spaces, the central spaces, the compatibility of the tori) into
`CentralizerArrangement` and states their existence.

## Root realizations

`RootRealization i R`, for a commutative group scheme `A₀` with
`i : A₀ → G`, realizes a finite set `R ⊆ E` as the relative roots of `A₀`
in `G`:

- `split`: `A₀` is a split torus.
- `space`, `equiv`: a subspace of `E` with a real linear isomorphism
  \(\mathbb R\otimes_{\mathbb Z}X_*(A_0)\cong\) `space`.
- `pad`, `padRoots`, `padSpan`: an auxiliary root set (`IsRootSet`) whose
  span is the orthogonal complement of `space`.
- `roots`: a vector \(\alpha\) of `E` lies in `R` exactly when it lies in
  `pad`, or it lies in `space` and some relative root \(\chi\) of `i`
  (`relativeRoots i`) satisfies
  \(\langle\alpha,\nu\rangle=\langle\chi,\nu\rangle\) for every cocharacter
  \(\nu\) of `A₀`. Here \(\nu\) also denotes its image in `space`, and the
  right side is `latticePairing`.

The auxiliary roots are a device of the formalization, not of the source.
They are orthogonal to `space`, so they vanish on every subtorus space:
they change no positive set `posSet`, regularity condition, chamber
(`parabolics`), face, face space or Levi space of a subspace of `space`.
What they change is the flats in all of `E`: with them, the Levi spaces
(`IsLeviSpace`) and the central space (`centralSpace`) of `R` are those
computed inside `space`. Without them, a Levi space of `R` would contain
the orthogonal complement of `space`. The realizations of `G` and of \(D\),
whose split ranks may differ, could then share one `E` only when both
spaces are all of `E`.

`restrictCharacter f χ` is the restriction \(\chi\circ f\) of a rational
character of `M` along `f : A → M`, as a character of `A`.

In namespace `RootRealization`, for `Rr : RootRealization i R`:

- `vector ν` is the vector of `E` that represents a cocharacter \(\nu\) of
  `A₀`.
- `subtorusSpace f`, for a morphism `f : A ⟶ A₀`, is the real span of the
  vectors of the cocharacters \(\nu\circ f\) of `A`. For the maximal split
  central torus of a Levi subgroup this is the space
  \(\mathfrak a\) of that Levi subgroup. The theorem
  `vector_mem_subtorusSpace` says that the generators lie in it.
- `RealizesReflections` says that the inner product of `E` is invariant
  under the relative Weyl group, in the form needed for the realized roots.
  For every root \(\alpha\) of `R` in `space` there is a rational point `n`
  of `normalizerPoints i` whose automorphism `normalizingAut i n` of `A₀`
  acts on cocharacters as the orthogonal reflection
  \(\nu\mapsto\nu-\frac{2\langle\nu,\alpha\rangle}{\langle\alpha,\alpha\rangle}\alpha\).
  This is where W4 p. 120 enters: there the form is invariant under the
  normalizer of the torus, so an element of the normalizer that fixes a
  hyperplane acts as the orthogonal reflection. Without this condition the
  form need not be tied to the group. For example, take `GL₂` and a form in
  which the coroot is not orthogonal to the centre: the heights of the two
  Borel subgroups through the diagonal torus then differ along the coroot,
  and that line is not the line of the realized root vector.
- `RealizesUnipotent f N` says that the subgroup `N` attached to a chamber
  is the right unipotent radical. At the chamber of `subtorusSpace f` that
  contains the vector of a regular cocharacter \(\nu\) of `A` (the chamber
  `posSet R` of that vector, regular in the sense of `IsRegular`), `N` is
  the group of rational points of `Dynamic.unipotent` of \(\nu\), that is,
  of the unipotent radical \(U_G(\nu)\) of the parabolic subgroup that
  \(\nu\) defines.
- `RealizesPairing f fM pair` says that a pairing of the fixed characters
  of `M` with `subtorusSpace f` is the pairing of characters with
  cocharacters: \(\langle\chi,\nu\rangle=\langle\chi\circ f_M,\nu\rangle\).

## The central tori

`LeviTorus Rr m δ θ` is the torus \(A_{\tilde M}\): the maximal split torus
of the identity component of the \(\delta\)-fixed centre of a Levi subgroup
`m : M → G`. Its fields are the following.

- `torus`, `split`: a split torus \(A\).
- `f`, `fM`, `inLevi`: morphisms \(A\to A_0\) and \(A\to M\), compatible in
  `G`.
- `fixed`: \(A\) is fixed by the algebraic automorphism \(\delta\).
- `centralizer`: the centralizer of \(A\) in `G` is represented by
  `m`, that is, it is \(M\).
- `injective`, `finiteIndex`: restriction of the \(\theta\)-fixed
  characters of \(M\) to \(A\) is injective and its image has finite index
  in \(X^*(A)\).

Mathematically, these conditions make `fM` an isogeny onto
\(A_{\tilde M}\). The centralizer and `fixed` conditions put the image of
\(A\) in the \(\delta\)-fixed centre of \(M\). The character conditions
give \(X^*(M)^\theta\otimes\mathbb Q\cong X^*(A)\otimes\mathbb Q\), so the
kernel of `fM` is finite and its image has the dimension of
\(A_{\tilde M}\). The file does not prove this; it explains why the
structure pins the torus down. For \(D\), `LeviTorus Rr (L.l ≫ L.p)
(𝟙 P.D) (MulEquiv.refl _)` is the maximal split central torus \(A_R\) of
\(R\).

An instance gives the rational points of `P.D` the topology induced by
\(F\), as `TwistedHeightData` does for any affine group scheme.

## Actual heights

`CentralizerHeightData.IsActual L Rr' V' Rr V CH` says that height data
`CH` for the descent (`CentralizerHeightData`) are built on the actual
groups:

- on \(G\): the model `T.ambient`, the Levi model `T.levi`, the embedding of
  \(M(F)\) induced by `m`, and \(\theta\) the action `T.leviAction` of
  \(\delta\) on \(M(F)\);
- on \(D\): the model `C.model` of \(K_\eta\), the embedding of \(R(F)\) in
  \(D(F)\), and the identity automorphism;
- on both sides, pairings and unipotent subgroups realized by the tori
  `V'` (\(A_{\tilde M}\)) and `V` (\(A_R\)), as in `RealizesPairing` and
  `RealizesUnipotent`;
- the map `j` is the inclusion \(D(F)\to G(F)\) and the Levi map is the
  inclusion \(R(F)\to M(F)\).

`CentralizerHeightStatement` says that such data exist. Its hypotheses are
the following.

- A `TwistedLeviModel` `T`, a `CentralizerPoint` `P`, a `CentralizerModel`
  `C` and a `CentralizerLevi` `L`.
- A twisted unit `UD` of the untwisted space of \(D(F)\) whose compact
  subgroup is \(K_\eta\) and whose origin is \(1\).
- Root realizations `Rr'` of roots `R'` of a torus of \(G\) and `Rr` of
  roots `R` of a torus of \(D\), in the same space `E`, with central tori
  `V'` for \(M\) and `V` for \(R\).
- A morphism `g : A_{\tilde M} ⟶ A_R` compatible with the maps to \(M\)
  (`hg`) and with the two realizations (`hκ`). This is the inclusion
  \(Z^{\theta,0}_M\subset Z^0_R\) on split parts. It makes
  \(\mathfrak a_{\tilde M}\subset\mathfrak a_R\) inside `E`.
- `horth`: a cocharacter of \(A_R\) on which every \(\theta\)-fixed
  character of \(M\), restricted to \(R\), vanishes has its vector
  orthogonal to \(\mathfrak a_{\tilde M}\). These cocharacters span the
  kernel \(\mathfrak a_R^{\tilde M}\) of the natural projection
  \(\mathfrak a_R\to\mathfrak a_{\tilde M}\), so the hypothesis says that
  this projection is the orthogonal projection for the inner product of
  `E`. That inner product plays the role of Waldspurger's extended
  quadratic form, and the descent formula of p. 143 projects
  orthogonally to \(\mathfrak a_{\tilde M}\).

The conclusion is an existence statement, as in `TwistedHeightData`. The
heights are not built here from Iwasawa decompositions.

## The lemma for the actual heights

`twistedWeight_eq_descentWeight_of_centralizerHeight` takes
`CentralizerHeightStatement`, the hull and projection statements
`WeightHullStatement` and `WeightProjectionStatement`, the data and
hypotheses above, and further hypotheses: `R'` and `R` are root sets with
Levi spaces \(\mathfrak a_{\tilde M}\) and \(\mathfrak a_R\), the central
space of `R'` lies in that of `R`, and \(\xi\) is a transverse offset. It
gives actual height data `CH` such that at every point \(x\) of \(D(F)\)
where both families of heights, negated, are positive orthogonal sets, the
twisted weight at the height of \(x\) in \(G\) equals `descentWeight` at its
height in \(D\). This is the formula of the lemma of p. 143.

The proof takes `CH` from the statement. It proves
\(\mathfrak a_{\tilde M}\subset\mathfrak a_R\) from `hκ`: each generating
vector of \(\mathfrak a_{\tilde M}\) is the vector of a cocharacter of
\(A_R\). It then applies `CentralizerHeightData.twistedWeight_eq_descentWeight`.
