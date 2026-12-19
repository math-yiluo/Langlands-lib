# Inputs for the root arrangements of the centralizer descent

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009) (cited below as W4), §1.12, p. 119 (a twisted Levi subgroup
\(\tilde M\) with an \(F\)-rational pinning of a Borel pair \((B,T)\),
\(T\subset M\)), §2.1, p. 120 (the space
\(\mathfrak a_{\tilde M}=X_*(Z_M^0)^{\theta,\Gamma_F}\otimes\mathbb R\) inside
\(\mathfrak a_0=X_*(T)\otimes\mathbb R\), and a positive definite quadratic
form on \(\mathfrak a_0\) invariant under \(\theta\) and
\(\mathrm{Norm}_G(T)\)), p. 137 (restricted roots form a root system, after
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Astérisque 255 (1999),
§1.3, cited below as KS), and §4.3, pp. 142–143 (the
connected centralizer \(D\), its Levi subgroup \(R\), the inclusion
\(\mathfrak a_{\tilde M}\subset\mathfrak a_R\) and the extension of the form
to \(\mathfrak a_R\) "with the same properties").

This file contains five propositions about the actual group schemes. It states
them and does not prove them. Together they are what the Euclidean
construction of §4.3 uses from the groups: an invariant form, the two relative
root data with the tori \(A_{\tilde M}\) and \(A_R\), the transfer of central
directions from \(G\) to \(D\), and one orthogonality. That construction is
the existence of a `CentralizerArrangement`, stated as
`CentralizerArrangementStatement` in
`Langlands.Endoscopy.Weighted.CentralizerArrangement`. The five propositions
are meant to contain everything that construction needs from the groups, the
rest being linear algebra; this module does not itself derive
`CentralizerArrangementStatement` from them.

All five quantify over a nonarchimedean local field `F` and the twisted
hyperspecial Levi data `T : TwistedLeviModel B U m` of
`Langlands.Endoscopy.Weighted.TwistedLeviModel`. Statements about \(D\) also
quantify over a point `P : CentralizerPoint T i j` with connected centralizer
`P.D` and its embedding `P.incl : P.D ⟶ G`, a model `C : CentralizerModel P`
and a Levi subgroup `L : CentralizerLevi C` of \(D\) (written \(R\) in the
source, with maps `L.l ≫ L.p : L.R ⟶ P.D` and `L.rM : L.R ⟶ M`).

## Data of a Levi torus

`LeviTorusData i m δ θ` has the fields of `LeviTorus` in
`Langlands.Endoscopy.Weighted.CentralizerRealization`, without the realization
in a Euclidean space: a split torus `torus` with maps `f : torus ⟶ A₀` and
`fM : torus.toGrp ⟶ M` with `fM ≫ m = groupHom f ≫ i` (`inLevi`), fixed by `δ`
(`fixed`), whose centralizer in `G` is represented by `m` (`centralizer`), such
that restriction along `fM` is injective on the `θ`-fixed characters of `M`
(`injective`) and has image of finite index in `X^*(torus)` (`finiteIndex`).
For \(m=M\to G\) and \(\theta\) the action of \(\delta\) on \(M\), this is the
torus \(A_{\tilde M}\).

- `LeviTorusData.space` is the image of `cocharacterMapReal f`, the space
  \(\mathfrak a\) inside \(\mathbb R\otimes X_*(A_0)\).
- `LeviTorusData.toLeviTorus Rr` is the `LeviTorus` with the same fields, for
  any realization `Rr : RootRealization i R`.

`rootFlat i h₀` is the common kernel in \(\mathbb R\otimes X_*(A_0)\) of the
relative roots of `i` that vanish at `h₀`:
`rootAnnihilator A₀ {χ | χ ∈ relativeRoots i ∧ eval A₀ χ h₀ = 0}`.

## The five propositions

**`TwistedCocharacterFormStatement`** (an invariant quadratic form on
cocharacters). For every `T` there is a function
`Q : ((Gm _).toGrp ⟶ G) → ℝ` on the cocharacters of \(G\) such that

- `Q (c ≫ (G.innerIso g).hom) = Q c` for every rational point `g` of \(G\);
- `Q (c ≫ T.δ.hom) = Q c`;
- for every split torus `S` and every `s : S.toGrp ⟶ G` whose underlying
  morphism of schemes is a monomorphism, some symmetric bilinear form `β` on
  `V S` \(=\mathbb R\otimes X_*(S)\), positive definite (`0 < β x x` for
  `x ≠ 0`), has `β (1 ⊗ ν) (1 ⊗ ν) = Q (groupHom ν ≫ s)` for every cocharacter
  `ν` of `S`.

Origin: W4 §2.1 (p. 120) asks for a positive definite form on
\(X_*(T)\otimes\mathbb R\) invariant under \(\theta\) and
\(\mathrm{Norm}_G(T)\), that is, under \(\theta\) and the Weyl group. On a
reductive group such a form gives a function on all cocharacters, invariant
under conjugation, by conjugating a cocharacter into the maximal torus. It is
\(\delta\)-invariant because \(\delta\) is, up to an inner automorphism, the
automorphism of finite order \(\theta\) of `T.pinning` (one averages the form
over the group that \(\theta\) generates). This proposition records only the
properties of the form that the construction uses. The form is one function on
cocharacters of \(G\), so every torus of \(G\), and every torus of \(D\)
through `P.incl`, receives the restriction of one form. This is how the
proposition makes the form on \(\mathfrak a_R\) extend the form on
\(\mathfrak a_{\tilde M}\).

**`TwistedRootDatumStatement`** (the relative root datum of \(\tilde G\)).
For every `T` there are a split torus `i : A₀ ⟶ G` with `Mono i.hom.hom.left`
(the torus \(A_{\tilde M_0}\) of a minimal twisted Levi subgroup), finitely
many relative roots (`(relativeRoots i).Finite`), reflection data
`RelativeRootReflectionData i` (a rational point of the normalizer acting on
characters as the reflection in each relative root, with integral coroot), a
`LeviTorusData i m T.δ.hom T.leviAction` (the torus \(A_{\tilde M}\)) and a
point `h₀` of \(\mathbb R\otimes X_*(A_0)\) with `L.space = rootFlat i h₀`.

Origin: W4 §2.1, p. 120, places \(\mathfrak a_{\tilde M}\) inside
\(\mathfrak a_0\), and W4 p. 137 uses, after KS §1.3, that the restrictions of
the roots to the identity component of the torus fixed by the twisting
automorphism form a root system (written there for the dual group
\(\hat G\)). The proposition records the rational form of this on the group
side: the relative roots of a maximal split torus of the fixed part, with
reflections realized by rational points, and \(\mathfrak a_{\tilde M}\) is a
flat of the arrangement of these roots.

**`CentralizerRootDatumStatement`** (the relative root datum of the connected
centralizer). For `T`, `P`, `C`, `L` and every
`L' : LeviTorusData i' m T.δ.hom T.leviAction` (a torus \(A_{\tilde M}\)
through some `i' : A₀' ⟶ G`), there are a split torus `i₀ : A₀ ⟶ P.D` with
`Mono i₀.hom.hom.left` and `Mono (i₀ ≫ P.incl).hom.hom.left`, finitely many
relative roots, reflection data `RelativeRootReflectionData i₀`, a
`LeviTorusData i₀ (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)` `L₀` (the torus
\(A_R\)), a homomorphism `g : L'.torus ⟶ L₀.torus` with
`groupHom g ≫ L₀.fM ≫ L.rM = L'.fM`, and a point `h₀` with
`L₀.space = rootFlat i₀ h₀`.

Origin: W4 §4.3, p. 142: \(D\) is a connected reductive group, \(R\) is a Levi
subgroup of \(D\) with \(T^*\subset R\subset M_\eta\), and
\(A_{\tilde M}\subset A_R\).

**`CentralizerCentralDirectionStatement`** (central directions of \(G\) are
central in \(D\)). Let `S` be a split torus with maps `f' : S ⟶ A'` and
`f : S ⟶ A` to split tori `i' : A' ⟶ G` and `i₀ : A ⟶ P.D` with
`groupHom f' ≫ i' = groupHom f ≫ i₀ ≫ P.incl`. If the image of a real
cocharacter `x` of `S` in \(\mathbb R\otimes X_*(A')\) lies in
`relativeCentralDirections i'` (it is killed by every relative root of `A'`
in \(G\)), then its image in \(\mathbb R\otimes X_*(A)\) lies in
`relativeCentralDirections i₀`.

Origin: the inclusion \(\mathfrak a_{\tilde G}\subset\mathfrak a_D\) of W4
§4.3. A cocharacter killed by all the relative roots of \(G\) is central in
\(G\) up to a finite multiple, hence central in \(D\subset G\).

**`CentralizerOrthogonalityStatement`** (orthogonality of the extended form).
Let `Q` have the three properties of `TwistedCocharacterFormStatement`. Let
`L'` be a torus \(A_{\tilde M}\) of `G`, `L₀` a torus \(A_R\) of the Levi
`L` of \(D\), and `g : L'.torus ⟶ L₀.torus` with
`groupHom g ≫ L₀.fM ≫ L.rM = L'.fM`. If every \(\theta\)-fixed character of
\(M\), restricted along `L₀.fM ≫ L.rM`, pairs to zero with a cocharacter `ν`
of `L₀.torus`, then for every cocharacter `ν'` of `L'.torus`

`Q (groupHom (ν + ν' ≫ g) ≫ L₀.fM ≫ L.rM ≫ m) = Q (groupHom ν ≫ L₀.fM ≫ L.rM ≫ m) + Q (groupHom (ν' ≫ g) ≫ L₀.fM ≫ L.rM ≫ m)`.

Origin: W4 §4.3, p. 143. For a form invariant under \(\theta\) and the Weyl
group, the kernel in \(\mathfrak a_R\) of the \(\theta\)-fixed characters of
\(M\) is orthogonal to \(\mathfrak a_{\tilde M}\). In terms of the quadratic
form this is the displayed additivity. The proposition quantifies over all
such `Q`, so that it applies to the form chosen in
`TwistedCocharacterFormStatement`.
