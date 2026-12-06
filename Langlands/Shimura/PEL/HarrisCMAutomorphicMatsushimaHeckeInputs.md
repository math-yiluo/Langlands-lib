# Analytic inputs of Matsushima's formula for Harris automorphic forms

The module `Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs` states
three analytic propositions about the Harris similitude group \(GG\) of central
simple unitary data `D` with Harris signature charts `C`. The file states them and
does not prove them. Together with the infinitesimal character of the finite part
(`HarrisFinitePartInfinitesimalCharacterStatement`) and Wigner's lemma
(`HarrisCohomologyInfinitesimalCharacterStatement`), both in
`Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs`, they are the
analytic facts behind Matsushima's formula for the Hecke multiplicities,
`CMHarrisAutomorphicMatsushimaHeckeStatement` of
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeStatement`: the
decomposition of the automorphic forms into irreducible pieces, the finiteness of
the pieces that contribute at a fixed level and infinitesimal character, and the
irreducibility of the `(𝔤, K_∞)`-modules of the archimedean components.

The vocabulary is that of `Langlands.Shimura.PEL.HarrisKottwitzRealTests` and of the
modules on automorphic forms of the similitude group:

- a representation of \(G = GG(\mathbb R)\) is a Hilbert realization
  `RealRepresentation D C`: a topologically irreducible, `K_∞`-admissible continuous
  representation on a Hilbert space, with the action `compactAction` of
  \(K_\infty=\)`D.archimedeanCentralizer C` (the centralizer of the Harris
  homomorphism \(h\)) and the differentiated action `lie` of
  \(\mathfrak g_{\mathbb C}=\)`D.complexLieAlgebra` on the subspace `finitePart` of
  `K_∞`-finite vectors;
- `D.automorphicForms C` is the space \(\mathcal A\) of automorphic forms on
  \(GG(\mathbb A)\), with the right translation actions `automorphicKAction` of
  \(K_\infty\) and `automorphicFiniteAction` of \(GG(\mathbb A_f)\) and the action
  `automorphicLie` of \(\mathfrak g_{\mathbb C}\);
- for a character \(\chi_0\) of the positive real scalars \(\mathbb R_{>0}\)
  (`positiveRealScalars`), which lie in the centre of \(G\) and in \(K_\infty\)
  through `positiveRealScalarStabilizer`, `automorphicCharacterForms C _ χ₀` is the
  subspace \(\mathcal A_{\chi_0}\) of forms on which \(\mathbb R_{>0}\) acts by
  \(\chi_0\), with the restricted actions `automorphicCharacterKAction`,
  `automorphicCharacterLieAction` and `automorphicCharacterFiniteAction`;
- `HasCentralCharacter` says that the centre of \(G\) acts through a character by
  scalars, and `IsUnitaryOnNormOne` that the representation is unitary on the
  norm-one slice.

## Irreducibility of the `K_∞`-finite vectors

`KottwitzReal.HarrisRealFinitePartIrreducibilityStatement D C`: assume the Harris
rank alternative, \(3\le n\) or a real place other than the distinguished one. Then
for every representation `P` with a central character \(\omega\), the
`(𝔤, K_∞)`-module of `K_∞`-finite vectors is irreducible
(`IsIrreducibleGKModule P.compactAction P.lie`).

This is Harish-Chandra's theorem that an admissible Hilbert representation is
topologically irreducible if and only if its `K`-finite vectors form an irreducible
`(𝔤, K)`-module (Wallach, *Real Reductive Groups I*, Theorem 3.4.12, printed
p. 86), applied to a group whose maximal compact subgroup meets every connected
component. Both hypotheses are needed here, to reduce to that situation.

Under the rank alternative the hermitian form at some real place is definite or of
unequal signature, so every element of \(G\) has positive multiplier. Since the
multiplier of the scalar \(r\) is \(r^2\), this gives
\(G=\mathbb R_{>0}\times H\), where \(H\) is the multiplier-one subgroup, a
product of connected unitary groups \(U(p,q)\). Correspondingly
\(K_\infty=\mathbb R_{>0}\times K_c\), with \(K_c\) a maximal compact subgroup of
\(H\), and \(\mathfrak g=\mathbb R\oplus\mathfrak h\). The central character makes
\(\mathbb R_{>0}\) act by scalars, and the line \(\mathbb R\) of scalars in
\(\mathfrak g\) then acts by scalars too. So the closed \(G\)-invariant subspaces are the
closed \(H\)-invariant subspaces. The `K_∞`-finite vectors are the `K_c`-finite
vectors, `K_∞`-admissibility is `K_c`-admissibility, and the
`(𝔤, K_∞)`-submodules of the finite vectors are their `(𝔥, K_c)`-submodules.
Wallach's theorem for the connected group \(H\), applied to the restriction of the
representation, then gives the conclusion. The example \(G = GU(1,1)\) in
`HarrisTemperedCohomologyVanishingInputs.md` shows that the conclusion fails
without the rank alternative: there \(K_\infty\) misses the component of elements
of negative multiplier.

## Discrete decomposition of the automorphic forms

`HarrisAutomorphicCharacterSpectralDecompositionStatement D C`: let `A` be a
division algebra (`D.IsDivision`) and \(\chi_0\) a character of \(\mathbb R_{>0}\).
There are an index type \(T\) and, for each \(t\in T\), a representation
\(P_t\) of \(G\), a complex vector space \(U_t\) with a representation \(\sigma_t\)
of \(GG(\mathbb A_f)\), and a linear map
\[\Psi_t : (P_t)_{K_\infty}\otimes U_t\to\mathcal A_{\chi_0}\]
such that

- \(P_t\) is unitary on the norm-one slice and has a central character;
- \(\sigma_t\) is admissible and irreducible;
- \(\Psi_t\) is injective and intertwines \(P_t(k)\otimes 1\) with right
  translation by \(k\in K_\infty\), \(P_t(X)\otimes 1\) with the action of
  \(X\in\mathfrak g_{\mathbb C}\), and \(1\otimes\sigma_t(g)\) with right
  translation by \(g\in GG(\mathbb A_f)\);
- \(\mathcal A_{\chi_0}\) is the internal direct sum of the ranges of the
  \(\Psi_t\) (`DirectSum.IsInternal`): every form is uniquely a finite sum of
  elements of these ranges.

The unitarity of the real factors is only asked on the norm-one slice, because
\(\chi_0\) need not be unitary. If \(\mathcal A_{\chi_0}=0\), the empty family
works. A nonzero form in \(\mathcal A_{\chi_0}\), evaluated along an orbit of
\(\mathbb R_{>0}\), shows that \(\chi_0\) is smooth. Then
\(\eta(g)=\chi_0(|\nu(g)|_{\mathbb A}^{1/2})\), with \(\nu\) the multiplier, is a
character of \(GG(\mathbb A)\). It is trivial on \(GG(\mathbb Q)\) by the product
formula, trivial on compact open subgroups of \(GG(\mathbb A_f)\), and equal to
\(\chi_0\) on \(\mathbb R_{>0}\), since the multiplier of the scalar \(r\) is
\(r^2\). Multiplication by \(\eta^{-1}\) maps \(\mathcal A_{\chi_0}\) bijectively
onto the forms invariant under \(\mathbb R_{>0}\), and it twists all the actions
by \(\eta^{-1}\). This is the twist that Borel–Jacquet, *Automorphic forms and
automorphic representations* (1979), §2.2 (printed p. 193), use to reduce a
quasi-character of the centre to a unitary one.

For a division algebra the group is anisotropic modulo its centre, so the quotient
\(X=GG(\mathbb Q)\mathbb R_{>0}\backslash GG(\mathbb A)\) is compact and there
are no proper rational parabolic subgroups, so every function in \(L^2(X)\) is
cuspidal. The forms invariant under \(\mathbb R_{>0}\) are continuous functions on
\(X\). They are therefore bounded, satisfy the growth condition of Borel–Jacquet
§4.2(d) (printed p. 195), and lie in \(L^2(X)\).

The rational scalars form the maximal \(\mathbb Q\)-split torus
\(Z=\mathbb G_m\) in the centre of \(GG\). The compact abelian group
\(Z(\mathbb A)/Z(\mathbb Q)\mathbb R_{>0}\) acts on \(L^2(X)\), so \(L^2(X)\) is
the Hilbert sum of the subspaces \(L^2_\psi\) on which \(Z(\mathbb A)\) acts by a
unitary character \(\psi\) of \(Z(\mathbb A)/Z(\mathbb Q)\) trivial on
\(\mathbb R_{>0}\). A form fixed by a compact open subgroup \(J\) lies in the sum
of the \(L^2_\psi\) with \(\psi\) trivial on \(Z(\mathbb A_f)\cap J\). There are
finitely many such \(\psi\), because
\(Z(\mathbb A)/Z(\mathbb Q)\mathbb R_{>0}(Z(\mathbb A_f)\cap J)\) is finite. The
components of the form, obtained by averaging over the compact group, are again
automorphic forms. Each \(L^2_\psi\) is \(L^2\) with a fixed character of
\(Z(\mathbb A)\) modulo \(Z(\mathbb Q)\), the setting of the theorem of Gelfand
and Piatetski-Shapiro quoted in Borel–Jacquet §4.6 (printed pp. 196–197). So
\(L^2_\psi\) is a discrete Hilbert sum, with finite multiplicities, of closed
irreducible invariant subspaces, and the admissible vectors in those subspaces are
the cusp forms with central character \(\psi\).

Admissible vectors there are finite under a maximal compact subgroup
\(K_{\max}\) of \(G\). After the twist \(\mathbb R_{>0}\) acts trivially, so the
`K_∞`-finite vectors are the vectors finite under \(K_c=K_\infty\cap H\), the
multiplier-one part of the Harris stabilizer, where \(H\) is the multiplier-one
subgroup of \(G\). As explained in the finiteness section below, \(K_c\) has finite
index in a maximal compact subgroup containing it, so the \(K_c\)-finite vectors
are the \(K_{\max}\)-finite vectors. Hence every automorphic form invariant under
\(\mathbb R_{>0}\) is a finite sum of admissible vectors of the irreducible
subspaces of the finitely many \(L^2_\psi\) it meets. Each irreducible subspace
is the completed tensor product of an irreducible unitary representation
\(\pi_t\) of \(G\), which has a central character by Schur's lemma and is
admissible by Harish-Chandra, and an irreducible admissible representation
\(\tau_t\) of \(GG(\mathbb A_f)\). Its admissible vectors are
\((\pi_t)_{K_\infty}\otimes\tau_t\). Multiplication by \(\eta\) carries these
summands back to \(\mathcal A_{\chi_0}\). It gives \(P_t=\pi_t\otimes\eta_\infty\)
and \(\sigma_t=\tau_t\otimes\eta_f\), the twists by the real and finite-adelic
components of \(\eta\). The representation \(P_t\) is irreducible, admissible and
has a central character, and it is unitary on the norm-one slice, where
\(\eta_\infty=1\). In general it is not unitary on \(G\): the scalar \(r\) acts by
\(\chi_0(r)\). The twist \(\sigma_t\) is still irreducible and admissible.

## Finiteness at a fixed level and infinitesimal character

`HarrisAutomorphicCharacterFiniteLengthStatement D C`: let `A` be a division
algebra, \(\chi_0\) a character of \(\mathbb R_{>0}\), \(J\) a compact open
subgroup of \(GG(\mathbb A_f)\) and \(c\) a function on the centre
\(Z(\mathfrak g_{\mathbb C})\) of \(U(\mathfrak g_{\mathbb C})\). If
\((M_i)_{i\in\iota}\) is an independent family (`iSupIndep`) of nonzero subspaces of
\(\mathcal A\), each contained in \(\mathcal A_{\chi_0}\), stable under
\(K_\infty\) and \(\mathfrak g_{\mathbb C}\), consisting of \(J\)-fixed forms, and
on which every \(z\in Z(\mathfrak g_{\mathbb C})\) acts by the scalar \(c(z)\),
then \(\iota\) is finite.

This statement does not assume the rank alternative. The compact subgroup used for
types is \(K_c=K_\infty\cap H\), the multiplier-one part of the Harris stabilizer
\(K_\infty\) (the centralizer of \(h\), which contains \(\mathbb R_{>0}\) and is not
compact), where \(H\) is the connected multiplier-one subgroup of \(G\). Every
element of \(K_\infty\) has positive multiplier
(`CentralSimpleUnitaryData.multiplier_pos_of_mem_archimedeanCentralizer` in
`Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact`: for \(g\in K_\infty\)
the Rosati involution \(\tau\) attached to \(h(i)\) satisfies
\(\tau(g)g=\nu(g)\), and the trace form \(x\mapsto\operatorname{tr}(\tau(x)x)\) is
positive definite), so \(K_\infty\)
lies in the subgroup \(G^+=\mathbb R_{>0}\times H\) of elements of positive
multiplier. Hence \(K_\infty=\mathbb R_{>0}\times K_c\), and \(K_c\), the
centralizer of \(h\) in the product of unitary groups \(H\), is a maximal compact
subgroup of \(H\). On \(\mathcal A_{\chi_0}\) the factor \(\mathbb R_{>0}\) acts
by \(\chi_0\), so `K_∞`-finiteness and the `K_∞`-types there are `K_c`-finiteness
and the `K_c`-types. A compact subgroup of \(G\) containing \(K_c\) meets \(G^+\)
in a compact subgroup of \(\mathbb R_{>0}\times H\), which lies in \(H\) and so
equals \(K_c\). A maximal compact subgroup \(K_{\max}\) of \(G\) containing
\(K_c\) therefore contains it with index at most \(2\). So each
\(K_{\max}\)-type contains finitely many \(K_c\)-types, and each \(K_c\)-type
occurs in finitely many \(K_{\max}\)-types.

Normalize by the twist \(\eta\) of the decomposition statement. Multiplication by
\(\eta^{-1}\) carries \(\mathcal A_{\chi_0}\) onto the forms invariant under
\(\mathbb R_{>0}\). These are continuous functions on the compact quotient \(X\),
hence bounded, so they satisfy the growth condition of Borel–Jacquet §4.2(d). The
twist preserves \(J\)-invariance, because \(\eta\) is trivial on compact open
subgroups of \(GG(\mathbb A_f)\). It preserves \(K_c\)-types, because the real
component \(\eta_\infty\) is trivial on \(K_c\subseteq H\). Every \(M_i\) is
annihilated by the ideal \(I_c\) of \(Z(\mathfrak g)\) generated by the elements
\(z-c(z)\), which has codimension at most one in \(Z(\mathfrak g)\). Let
\(\alpha\) be the automorphism of \(U(\mathfrak g)\) induced by
\(X\mapsto X-d\eta_\infty(X)\) on \(\mathfrak g\). Since
\(u\cdot(\eta^{-1}f)=\eta^{-1}\,(\alpha(u)\cdot f)\), the twisted forms
\(\eta^{-1}M_i\) are all annihilated by the common ideal \(\alpha^{-1}(I_c)\).
This is again an ideal of finite codimension in \(Z(\mathfrak g)\): \(\alpha\)
commutes with the adjoint action of \(\mathfrak g\), since \(d\eta_\infty(X)\) is
a scalar, so \(\alpha\) preserves \(Z(\mathfrak g)\).

By Borel–Jacquet §4.3(i) (printed p. 195), a consequence of Harish-Chandra's
finiteness theorem, the automorphic forms of a fixed \(K_{\max}\)-type and level
\(J\) annihilated by a fixed ideal of finite codimension in \(Z(\mathfrak g)\) form
a finite-dimensional space. Apply this to the normalized forms and the ideal
\(\alpha^{-1}(I_c)\). By the comparison of types above, the same holds for a fixed
\(K_c\)-type. Twisting back by \(\eta\), the \(J\)-fixed forms in
\(\mathcal A_{\chi_0}\) of a fixed \(K_c\)-type on which \(Z(\mathfrak g)\) acts
through \(c\) form a finite-dimensional space. Each \(M_i\) is a `(𝔤, K_∞)`-module with infinitesimal
character \(c\), so it is a `(𝔥, K_c)`-module with an infinitesimal character, and
the factor \(\mathbb R_{>0}\) acts by \(\chi_0\). It is admissible by the
finite dimensionality just stated. A nonzero vector of a single \(K_c\)-type
generates a finitely generated admissible submodule, which has finite length
(Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations
of reductive groups*, I.5.5(c), printed p. 18), so \(M_i\) contains an irreducible
submodule. By Harish-Chandra there are, up to isomorphism, only finitely many
admissible irreducible `(𝔥, K_c)`-modules with a given infinitesimal character
(I.5.5(c) again), each with
a lowest \(K_c\)-type. Independence and the finite dimensionality of each of these
finitely many isotypic spaces therefore bound the number of the \(M_i\).
