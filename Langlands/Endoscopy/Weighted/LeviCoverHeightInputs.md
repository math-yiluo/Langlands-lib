# Inputs for the actual heights on the preimage of a face Levi subgroup

Source:

- J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
  Ann. 343 (2009):
  - §1.3, p. 107: for a subgroup \(H\) of \(G\), \(H_{sc}\) is the preimage of
    \(H\) in the simply connected cover \(G_{SC}\) of the derived group;
  - §4.4, p. 146: "D'après la décomposition d'Iwasawa, on peut décomposer la
    variable d'intégration en \(x=luk\), où \(l\in G_{X,sc}\backslash
    L_{sc}(F)\), \(u\in U_{Q_L}(F)\) et \(k\in K_{SC}\)", and later on the same
    page "Parce que \(K_{SC}\) est en bonne position par rapport à
    \(L_{sc}\) …";
  - §4.4, p. 147: "Pour \(l\in L_{sc}(F)\), on a
    \(v^{Q_L}_R(l)=v^L_R(l)=v^{L_{sc}}_{R_{sc}}(l)\)".

The source uses these facts without proof. This file states two of them in
the form that the construction of heights on \(L_{sc}\) needs, and states that
they suffice for `LeviCoverHeightStatement` (in
`Langlands.Endoscopy.Weighted.CentralizerCover`). It states these four
propositions and does not prove them.

## Setting

As in `Langlands.Endoscopy.Weighted.CentralizerCover`: `T` is a twisted
hyperspecial Levi model, `P : CentralizerPoint T i j` a point with connected
centralizer \(D\) = `P.D`, `C : CentralizerModel P` a model of \(D\) whose
integral points are \(K_\eta\), `L : CentralizerLevi C` a Levi subgroup of
\(D\) with group \(R\) = `L.R` and inclusion `L.l ≫ L.p : R ⟶ D`,
`A : CentralizerArrangement L` an arrangement (roots `A.R` in the space
`A.E`, the split component \(A_R\) = `A.V.torus` of \(R\), and
\(\mathfrak a_R\) = `A.Rr.subtorusSpace A.V.f`), `Q` a face with face Levi
subgroup `FLv : FaceLevi A.Rr A.V Q` (the Levi subgroup \(L_Q\) of \(D\),
centralizer of a cocharacter of \(A_R\), with \(R\subseteq L_Q\) by
`FLv.rL`), `Cv : CentralizerCover L` the simply connected cover
\(D_{SC}\) = `Cv.cover` of the derived group of \(D\) with its reductive model
`Cv.model` whose integral points are \(K_{SC}\), the preimage
\(R_{sc}\) = `Cv.leviSc` of \(R\) with `Cv.iR : R_sc ⟶ D_SC` and
`Cv.πR : R_sc ⟶ R`, and `FC : FaceCover Cv FLv` the preimage
\(L_{sc}\) = `FC.group` of \(L_Q\) with `FC.incl : L_sc ⟶ D_SC`,
`FC.π : L_sc ⟶ L_Q` and `FC.rS : R_sc ⟶ L_sc`.

## `LeviCoverPositionStatement`

For all such data:

1. there is an integral model `ML` of \(L_{sc}\), with reductive group, whose
   integral points are the preimage of \(K_{SC}\) under `FC.incl`, that is
   \(K_{SC}\cap L_{sc}(F)\);
2. there is an integral model `MR` of \(R_{sc}\), with reductive group, whose
   integral points are the preimage of \(K_{SC}\) under `Cv.iR`;
3. for every cocharacter \(\nu'\) of \(A_R\) whose image in
   \(\mathfrak a_R\) (`A.Rr.vector (ν' ≫ A.V.f)`) is regular for the roots
   `leviRoots A.R Q` of \(L_Q\), every \(g\in L_{sc}(F)\) is a product
   \(g=u\,r\,k\) with \(\pi(u)\) in the \(F\)-points of the unipotent radical
   `Dynamic.unipotent` of the cocharacter \(\nu'\) of \(L_Q\)
   (`CommGroupScheme.groupHom ν' ≫ A.V.fM ≫ FLv.rL`), \(r\in R_{sc}(F)\)
   (embedded by `FC.rS`) and \(k\in L_{sc}(F)\) whose image under `FC.incl`
   lies in \(K_{SC}\).

Origin. Parts 1 and 2 are what "\(K_{SC}\) est en bonne position par rapport
à \(L_{sc}\)" (p. 146) provides: a hyperspecial subgroup in good position with
respect to a Levi subgroup meets it in a hyperspecial subgroup of that Levi
subgroup, and \(R_{sc}\) is a Levi subgroup of \(L_{sc}\). Part 3 is the
Iwasawa decomposition of p. 146 inside \(L_{sc}\), for the parabolic subgroups
of \(L_{sc}\) with Levi component \(R_{sc}\). These are the preimages of the
parabolic subgroups of \(L_Q\) with Levi component \(R\); each of them is
defined by a cocharacter of \(A_R\) regular for the roots of \(L_Q\), and the
unipotent radical of the preimage maps isomorphically onto the unipotent radical
in \(L_Q\), which is why part 3 asks only for \(\pi(u)\) to lie in
`Dynamic.unipotent`.

## `LeviCoverCharacterStatement`

For all such data (without the arrangement and the face):

- (a) every rational character \(\chi\) of \(R_{sc}\) has a positive multiple
  \(n\chi\) that is the restriction along `Cv.πR` of a rational character of
  \(R\);
- (b) every rational character \(\chi\) of \(R\) whose restriction along
  `Cv.πR` is trivial has a positive multiple \(n\chi\) that is the restriction
  along `L.l ≫ L.p` of a rational character of \(D\).

Origin. The equality \(v^L_R(l)=v^{L_{sc}}_{R_{sc}}(l)\) of p. 147 compares
heights in \(\mathfrak a_{R_{sc}}=\operatorname{Hom}(X^*(R_{sc}),\mathbb R)\)
and in \(\mathfrak a_R\); it rests on the identification of
\(\mathfrak a_{R_{sc}}\) with \(\mathfrak a_R^D\) (recalled in the Markdown of
`Langlands.Endoscopy.Weighted.CentralizerCover`). By duality, (a) says that
the map \(\mathfrak a_{R_{sc}}\to\mathfrak a_R\) induced by `Cv.πR` is
injective, and (b) that its image contains the subspace \(\mathfrak a_R^D\) of
\(\mathfrak a_R\) on which the restrictions of the characters of \(D\) vanish.
Mathematically, the image of \(R_{sc}\) in \(R\) is \(R\cap D_{der}\), the map
\(R_{sc}\to R\cap D_{der}\) is an isogeny, and \(R\,D_{der}=D\) because \(R\)
contains a maximal torus of \(D\), so \(R/(R\cap D_{der})\cong D/D_{der}\);
the positive multiples absorb the passage through isogenies.

## `LeviCoverHeightInputStatement` and `LeviCoverHeightReductionStatement`

`LeviCoverHeightInputStatement` is the conjunction of the two statements above,
and `LeviCoverHeightReductionStatement` is the implication

`LeviCoverHeightInputStatement → LeviCoverHeightStatement`,

all in the universes `u v w w'` of `LeviCoverHeightStatement`.

Why the inputs suffice, in outline: the heights on \(L_{sc}\) are built on the
models of part 1 and 2, with Levi component \(R_{sc}\), the identity
automorphism, and the unipotent radical of a chamber taken as the elements of
\(L_{sc}(F)\) whose image lies in the corresponding unipotent radical of
\(L_Q\); part 3 gives the Iwasawa decomposition for each chamber, since every
chamber of the roots of \(L_Q\) in \(\mathfrak a_R\) contains the image of a
cocharacter of \(A_R\). The space of \(L_{sc}\) is realized inside `A.E` as
the span of the orthogonal of the central space of `leviRoots A.R Q` and the
image of \(\mathfrak a_{R_{sc}}\); the character statement makes the map from
\(\mathfrak a_{R_{sc}}\) to that image bijective and shows that it carries the
pairing of \(R_{sc}\) to the pairing of \(R\).
