# Tamely ramified descent of Moy–Prasad groups

This module states two results of Kaletha–Prasad on Moy–Prasad groups
attached to concave functions and their smooth integral models. The first is
Proposition 12.8.5, on the fixed points of a finite cyclic group of
automorphisms. The second is Proposition 12.9.4, tamely ramified descent,
which KP deduce from 12.8.5. Both are stated over the maximal unramified
extension \(K\) of a nonarchimedean local field \(F\). The module also defines
the groups \(G(K)_{x,f}\) for concave functions \(f\) with values in KP's
monoid \(\tilde{\mathbb R}\) of real, strict and infinite depths. It contains
definitions and statements only and proves none of the statements.

Sources.

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), cited as KP:
  Corollary 2.3.8 (printed p.81, PDF p.112); Corollaries 2.10.10 and 2.10.11
  (printed p.124, PDF p.155); formula (3.2.3) in §3.2(b) (printed p.149,
  PDF p.180); Definition 6.1.2 (printed p.199, PDF p.230);
  Definitions 7.3.1 and 7.3.3, Lemma 7.3.2 and Remark 7.3.5 (printed
  pp.246–247, PDF pp.277–278); Proposition 7.3.12 (printed p.250, PDF
  p.281); §8.5.1 and Theorem 8.5.2 (printed pp.310–311, PDF pp.341–342);
  §12.3.2 and the opening of §12.4 (printed p.445, PDF p.476); the opening of
  §12.8 (printed pp.459–460, PDF pp.490–491); Remark 12.8.4 and
  Proposition 12.8.5 with its proof (printed pp.462–463, PDF pp.493–494);
  §12.9.1 and Proposition 12.9.4 with its proof (printed pp.463–465, PDF
  pp.494–496); Definition B.10.8, Proposition B.10.10 and Lemma B.10.11
  (printed pp.690–691, PDF pp.721–722).
- The authors' *Corrections and additions* (version of 1 November 2024):
  - Section 1.6, replaced text (PDF pp.21–22). It defines
    \(\tilde{\mathbb R} = (\mathbb R \times \{0, 1\}) \cup \{\infty\}\), with
    \(r\) for \((r, 0)\) and \(r+\) for \((r, 1)\). It extends a descending
    filtration \(X_r\) to \(\tilde{\mathbb R}\) by
    \(X_{r+} = \bigcup_{s > r} X_s\). For a separated filtration, \(X_\infty\)
    is the distinguished point.
  - Chapter 12 (PDF p.48). In the statement of Proposition 12.8.5, the last
    sentence of the first paragraph is the hypothesis on the torus
    filtration at \(r = f(0)\). The correction moves it to just after the
    first sentence of the second paragraph, the sentence that introduces
    \(f\). The statement here follows the corrected order. The corrections
    do not change Proposition 12.9.4 or the proof of Proposition 12.8.5.

## Setting

\(F\) is a nonarchimedean local field with residue characteristic \(p\), and
\(K\) = `UnramifiedClosure F` is its maximal unramified extension inside a
separable closure, with ring of integers \(\mathcal O_K\) =
`fixedFieldIntegers F`. Building data over \(K\) are
`MaximalUnramified.BuildingData F`, which use the normalized valuation of
\(F\) extended to \(K\). Here \(B_G\) and \(B_H\) are building data for
groups \(G\) and \(H\) over \(K\), with maximal \(K\)-split tori
\(i_G : S \to G\) and \(i_H : S_H \to H\), apartments \(A(S)\) and
\(A(S_H)\), and reduced buildings \(B(G)\) and \(B(H)\).

The hypotheses `hZG : IsTorus BG.centralizer.Z` and
`hZH : IsTorus BH.centralizer.Z` say that the centralizers \(Z_G(S)\) and
\(Z_H(S_H)\) are tori. The Library's minimal congruent filtration
`minimalCongruentTorusFiltration` takes this as an argument. For connected
reductive groups over \(K\) the hypothesis always holds: such groups are
quasi-split (KP Corollary 2.3.8), so the centralizer of a maximal split
torus is a maximal torus.

## Depths in \(\tilde{\mathbb R}\)

Depths are elements of `DepthIndex`, the Library's model of
\(\tilde{\mathbb R}\) (module `Langlands.Geometry.Building.DepthIndex`).
Every depth is an ordinary depth `DepthIndex.ord r` \(= r\), a strict depth
`DepthIndex.strict r` \(= r+\), or \(\infty\) \(=\) `⊤`. The order is
\(r < r+ < s\) whenever \(r < s\), with \(\infty\) on top. Sums of strict
depths are strict: \(r + (s+) = (r + s)+\).

**Concave functions.** `KPApartmentData.IsDepthConcave f`, for
\(f : X^*(S) \to \tilde{\mathbb R}\), says that \(f(a + b) \le f(a) + f(b)\)
in \(\tilde{\mathbb R}\) whenever \(a\), \(b\) and \(a + b\) lie in
\(\hat\Phi = \Phi \cup \{0\}\). This is KP Definition 7.3.1. Only the values
of \(f\) on \(\hat\Phi\) are tested.

**Root filtrations.** `KPApartmentData.depthFiltration D x a d` is the
filtration \(U_{a,x,d}\) of the root group \(U_a(K)\) at a depth
\(d \in \tilde{\mathbb R}\):

- at an ordinary depth \(r\) it is \(U_{a,x,r}\) = `D.filtration x a r`;
- at a strict depth \(r+\) it is \(U_{a,x,r+} = \bigcup_{s>r} U_{a,x,s}\) =
  `D.filtrationPlus x a r` (module `KPRootFixerPlus`), as in the corrected
  §1.6;
- at \(\infty\) it is the trivial group. This is KP's
  \(U_{a,x,\infty} = \{1\}\) (Definition 6.1.2, axiom V1), and the
  distinguished point that the corrected §1.6 assigns to \(\infty\) for a
  separated filtration.

The lemmas `depthFiltration_ord`, `depthFiltration_strict` and
`depthFiltration_top` record these three cases.

**Torus filtrations.** `MaximalUnramified.BuildingData.depthTorusFiltration
B hT d` is the filtration of \(Z(K)\), \(Z = Z_G(S)\), at a depth \(d\). It
starts from the minimal congruent filtration \(Z(K)_r\)
(`minimalCongruentTorusFiltration`, KP Definition B.10.8), defined for
\(r \ge 0\):

- at an ordinary depth \(r\) it is \(Z(K)_r\), with \(r < 0\) read as \(0\);
- at a strict depth \(r+\) it is the subgroup generated by the
  \(Z(K)_s\), \(s \ge 0\), \(s > r\). As the filtration is descending, this
  is the union \(\bigcup_{s>r} Z(K)_s\); the Library's
  `minimalCongruentPlus_eq_coe_iSup` proves this for the point groups of the
  minimal congruent filtration;
- at \(\infty\) it is the trivial group.

The lemmas `depthTorusFiltration_ord`, `depthTorusFiltration_strict` and
`depthTorusFiltration_top` record these cases. A concave \(f\) has
\(f(0) \ge 0\) (KP Lemma 7.3.2(1)), and the statements assume \(f(0) > 0\),
so the reading of negative depths does not enter them.

## The groups \(G(K)_{x,f}\)

`MaximalUnramified.BuildingData.depthMoyPrasad B hT x f`, for a point
\(x \in A(S)\) and \(f : X^*(S) \to \tilde{\mathbb R}\), is the subgroup of
\(G(K)\) generated by

- the image in \(G(K)\) of the torus filtration \(Z(K)_{f(0)}\)
  (`depthTorusFiltration`), and
- the groups \(U_{a,x,f(a)}\) (`depthFiltration`) for all relative roots
  \(a\).

This is KP Definition 7.3.3: \(G(K)_{x,f}\) is generated by \(Z(K)_{f(0)}\)
and the blocks \(U_{a,x,f} = U_{a,x,f(a)} \cdot U_{2a,x,f(2a)}\),
\(a \in \Phi\). The Lean definition indexes over all relative roots, so when
\(2a\) is a root the group \(U_{2a,x,f(2a)}\) is a generator in its own
right. The generated group is the same: each block is generated by its two
factors, and each \(U_{a,x,f(a)}\) lies in its block. Only the values of
\(f\) on \(\hat\Phi\) enter, and the definition does not require \(f\) to be
concave.

**The torus filtration.** KP Remark 7.3.5 notes that \(G(K)_{x,f}\) depends
on the chosen filtration of \(Z(K)\). For integral models attached to concave
functions, KP §8.5.1 fixes it: "For general tori, we will use the minimal
congruent filtration of Definition B.10.8." The Library's Moy–Prasad groups
over \(K\) use the same filtration. `depthMoyPrasad_ord` says that for a
constant ordinary depth \(f = r\) with \(r \ge 0\), the group is
`minimalCongruentMoyPrasad B hT x r`.

## The conclusion of both propositions

Let \(\Theta\) be a group acting on \(H\) by \(\theta : \Theta \to
\operatorname{Aut} H\), and let \(c : G \to H\) represent the fixed points
\(H^\Theta\). `IsFixedPointRepresentation θ c` (module `WeilRestriction`)
says that \(c\) is a monomorphism. It also says that a point of \(H\) with
values in any scheme over the base factors through \(c\) exactly when every
\(\theta(t)\) fixes it. On \(K\)-points, \(c\) identifies \(G(K)\) with
\(H(K)^\Theta\). Let \(P \subseteq G(K)\) and \(Y \subseteq H(K)\) be
subgroups.

**The groups.** `MaximalUnramified.IsFixedPointDescent F θ c P Y` has two
fields:

- `stable`: \(\theta(t)(Y) = Y\) for every \(t \in \Theta\);
- `eq_comap`: \(P = c^{-1}(Y)\). As \(c\) identifies \(G(K)\) with
  \(H(K)^\Theta\), this is KP's \(P = Y^\Theta\).

**The models.** `MaximalUnramified.HasFixedPointModel F θ c P Y` is the
conjunction of two clauses:

- **existence**: there is a smooth model \(\mathcal H\) of \(H\) over
  \(\mathcal O_K\) with \(\mathcal H(\mathcal O_K) = Y\);
- **comparison**: for every smooth model \(\mathcal H\) of \(H\) with
  \(\mathcal H(\mathcal O_K) = Y\) there are
  - an action \(\theta_{\mathcal H} : \Theta \to \operatorname{Aut}
    \mathcal H\) whose base change to \(K\) is \(\theta\) (through the
    identification of the generic fibre of \(\mathcal H\) with \(H\)), and
  - a smooth model \(\mathcal G\) of \(G\) with \(\mathcal G(\mathcal O_K) =
    P\) and a homomorphism \(m : \mathcal G \to \mathcal H\) extending \(c\)
    that represents the fixed points \(\mathcal H^{\Theta}\) of
    \(\theta_{\mathcal H}\).

A model is an `IntegralModel (fixedFieldIntegers F) (UnramifiedClosure F) H`:
an affine flat group scheme of finite type over \(\mathcal O_K\) with an
identification of its generic fibre with \(H\). `IsSmooth` asks that it be
smooth, and `integralPoints` is the image of its \(\mathcal O_K\)-points in
\(H(K)\).

KP's model statement is \(\mathcal G_{x,f} = (\mathcal H_{x,F})^\Theta\).
Here \(\mathcal G_{x,f}\) and \(\mathcal H_{x,F}\) are the smooth models with
connected fibres whose \(\mathcal O_K\)-points are the given groups; KP
Theorem 8.5.2 constructs them for concave functions with values in
\(\tilde{\mathbb R} - \{\infty\}\). The existence clause asserts the model
\(\mathcal H_{x,F}\). The comparison clause describes
\((\mathcal H_{x,F})^\Theta\) without naming the models. By KP Corollary
2.10.11, taking \(\mathcal O_K\)-points is fully faithful on smooth affine
models of a given group. So a smooth model \(\mathcal H\) with
\(\mathcal H(\mathcal O_K) = Y\) is \(\mathcal H_{x,F}\) up to unique
isomorphism, and likewise the \(\mathcal G\) of the clause is
\(\mathcal G_{x,f}\). By Corollary 2.10.10, each \(\theta(t)\) extends to
\(\mathcal H\) because it preserves \(Y\), so the action
\(\theta_{\mathcal H}\) is the one KP use.

**Where the model clause applies.** KP's integral models (§8.5.1 and
Theorem 8.5.2) are attached to concave functions
\(f : \hat\Phi \to \tilde{\mathbb R} - \{\infty\}\). Both statements
therefore assert `HasFixedPointModel` under the hypothesis that \(f\) takes
no value \(\infty\) on \(\hat\Phi\) (`∀ b ∈ relativeRoots BG.i ∪ {0},
f b ≠ ⊤`). The pulled-back function \(F_f\) is then finite on
\(\hat\Phi(S_H, H)\), because the restriction of a root of \(H\) is a root of
\(G\) (hypothesis 4 below, which also holds in the situation of
Proposition 12.9.4). The group clauses `IsFixedPointDescent` are
asserted for all \(f\) with values in \(\tilde{\mathbb R}\), \(\infty\)
included, as in KP's Proposition 12.8.5.

## Proposition 12.8.5

`FixedPointMoyPrasadStatement` asserts the following. Let \(F\) be a
nonarchimedean local field, \(K = F^{\mathrm{ur}}\), \(H\) a connected
reductive group over \(K\), and \(\Theta\) a finite cyclic group whose order
is not divisible by \(p\) (`¬ ringChar 𝓀[F] ∣ Nat.card Θ`), acting on \(H\)
by \(\theta\). Let \(c : G \to H\) represent \(H^\Theta\), with \(G\)
connected reductive, and assume `IsCentralSplitToriCentral c`: every split
central torus of \(G\) is central in \(H\). Let \(B_G\), \(B_H\) be building
data over \(K\) with `hZG`, `hZH` as above, \(\rho\) an action of
\(\Theta\) on \(B(H)\) with `MaximalUnramified.IsThetaBuildingAction F θ BH ρ`,
and \(\iota\) = `emb` \(: B(G) \to B(H)\) a map with
`MaximalUnramified.IsFixedPointEmbedding BG BH c ρ emb`. Both predicates
come from the module `FiniteGroupBuilding`; the second describes the
fixed-point map of KP Theorem 12.7.1(1). Assume

1. **The torus \(T\).** \(h \in H(K)\) and \(f_0 : S \to S_H\) satisfy
   \(h\, f_0(s)\, h^{-1} = c(s)\). So \(T = h S_H h^{-1}\) is a maximal
   \(K\)-split torus of \(H\) containing \(c(S)\), and \(f_0\) is this
   inclusion read through conjugation by \(h\).
2. **The apartments.** \(a : A(S) \to A(S_H)\) is an affine map with
   \(\iota(y) = h \cdot a(y)\) for all \(y \in A(S)\). So \(\iota\) maps
   \(A(S)\) into the apartment of \(T\); this is KP's
   \(A(S, G) \subset A(T, H)\).
3. **\(T\) is \(\Theta\)-stable.** For each \(t \in \Theta\), \(u(t) : S_H
   \to S_H\) satisfies \(\operatorname{Int}(h) \circ i_H \circ u(t) =
   \theta(t) \circ \operatorname{Int}(h) \circ i_H\): \(\theta(t)\) maps
   \(T\) to itself, acting through \(u(t)\).
4. **The roots.** The restriction \(b \mapsto b \circ f_0\) maps the
   relative roots of \(S_H\) in \(H\) into and onto the relative roots of
   \(S\) in \(G\). Two roots \(b\), \(b'\) with the same restriction
   satisfy \(b' = b \circ u(t)\) for some \(t \in \Theta\). Conjugation by
   \(h\) carries these roots to the roots of \(T\), so this is KP's
   hypothesis that restriction maps \(\Phi(T, H)\) onto \(\Phi(S, G)\) with
   fibres the \(\Theta\)-orbits.
5. **\(f\).** \(f : X^*(S) \to \tilde{\mathbb R}\) is concave
   (`IsDepthConcave`) with \(f(0) > 0\) in \(\tilde{\mathbb R}\), and
   \(F_f(b) = f(b \circ f_0)\) is its pullback along restriction. The
   condition \(f(0) > 0\) allows \(f(0) = 0+\).
6. **The torus filtration.** For \(r = f(0)\), the preimage under \(c\) of
   \(h\, Z_H(S_H)(K)_r\, h^{-1}\) is \(Z_G(S)(K)_r\), in the depth-\(r\)
   torus filtrations `depthTorusFiltration` (images in \(H(K)\) and
   \(G(K)\)). Since \(Z_H(T) = h Z_H(S_H) h^{-1}\) and the filtration is
   functorial (KP Proposition B.10.10), this is KP's
   \((Z_H(T)(K)_r)^\Theta = Z_G(S)(K)_r\).

Let \(x \in A(S)\) and \(Y = h\, H(K)_{a(x), F_f}\, h^{-1}\), where
\(H(K)_{a(x),F_f}\) is `BH.depthMoyPrasad hZH (a x) F_f`. The group \(Y\) is
KP's \(H(K)_{x,F}\), formed with respect to \(T\) at the point
\(\iota(x)\). The statement asserts the conjunction of

- `IsFixedPointDescent F θ c (BG.depthMoyPrasad hZG x f) Y`: \(Y\) is
  \(\Theta\)-stable and \(G(K)_{x,f} = Y^\Theta\);
- if \(f\) takes no value \(\infty\) on \(\hat\Phi\),
  `HasFixedPointModel F θ c (BG.depthMoyPrasad hZG x f) Y`: \(Y\) is the
  group of \(\mathcal O_K\)-points of a smooth model of \(H\), and the fixed
  points of any such model are a smooth model of \(G(K)_{x,f}\).

**Hypotheses compared with KP.** KP state Proposition 12.8.5 under the
standing assumptions of §12.8 and §12.4. The opening of §12.8 assumes that
\(H\) is \(K\)-isotropic, that \(\Theta\) is a finite cyclic group of
automorphisms of \(H\), and that \(p \nmid |\Theta|\). The opening of §12.4
assumes, following §12.3.2, that the maximal \(K\)-split central torus of
\(G\) is central in \(H\); this is `IsCentralSplitToriCentral c`. The
statement here differs from KP's in three ways.

- It does not assume that \(H\) is \(K\)-isotropic. A \(K\)-anisotropic
  \(H\) is a torus, since it is quasi-split. Then there are no roots and both
  groups are the torus filtrations, so the statement reduces to the torus
  hypothesis and the model clause for tori.
- \(\theta\) need not be injective. Replacing \(\Theta\) by its image, a
  cyclic group of order dividing \(|\Theta|\), changes neither the fixed
  points nor the stable subgroups.
- It assumes that \(H^\Theta\) itself is connected (\(c\) represents
  \(H^\Theta\) and \(G\) is connected), where KP put \(G = (H^\Theta)^0\).
  The model clause compares \(\mathcal G_{x,f}\), a model of \(G\), with
  \((\mathcal H_{x,F})^\Theta\), whose generic fibre is \(H^\Theta\). The two
  can be equal only if \(H^\Theta\) is connected. Proposition 12.9.4 is the
  case \(H^\Theta = G\).

**KP's proof** (printed pp.462–463, PDF pp.493–494), with the indexing of
the product decomposition made explicit. Write \(r = f(0)\).

- *Stability.* \(F_f\) and \(\iota(x)\) are \(\Theta\)-invariant, so
  \(\theta(t)\) permutes the root filtrations \(U^H_{b,x,F_f(b)}\). It
  preserves \(Z_H(T)(K)_r\) by functoriality. Hence \(H(K)_{x,F}\) is
  \(\Theta\)-stable.
- *Product decomposition.* Choose a positive system \(\Phi(S, G)^+\). Its
  preimage \(\Phi(T, H)^+\) is a \(\Theta\)-stable positive system. Let
  \(\Phi(T, H)^{\pm,\mathrm{nd}}\) be the indivisible roots in
  \(\pm\Phi(T, H)^+\). For \(b\) indivisible, the block
  \(U^H_{b,x,F} = U^H_{b,x,F(b)} \cdot U^H_{2b,x,F(2b)}\) already contains
  the filtration of \(2b\) when \(2b\) is a root. Proposition 7.3.12(3)–(5)
  (with (4), since \(f(0) > 0\)) gives a bijective product map
  \[
  \prod_{b \in \Phi(T,H)^{-,\mathrm{nd}}} U^H_{b,x,F} \times Z_H(T)(K)_r
  \times \prod_{b \in \Phi(T,H)^{+,\mathrm{nd}}} U^H_{b,x,F}
  \to H(K)_{x,F},
  \]
  for any fixed order of the factors in each product. The torus factor is
  written as in KP's proof. Indexing by indivisible roots is what makes
  coordinates unique: if \(b\) and \(2b\) were both indexed, a nontrivial
  element of \(U^H_{2b,x,F(2b)}\) would occur in two factors. KP's displayed
  products over all of \(\Phi(T, H)^+\) are to be read in this way.
- *Grouping by \(\Theta\)-orbits.* Fix an indivisible \(a \in
  \Phi(S, G)^+\). Let \(B^1_a\) be the roots of \(\Phi(T, H)\) restricting
  to \(a\) and \(B^2_a\) those restricting to \(2a\) (empty unless \(2a\) is
  a root of \(G\); a divisible root \(2b\) of \(H\) with \(b \in B^1_a\)
  lies in \(B^2_a\)). Both sets are \(\Theta\)-stable. Let \(U^H_{B_a}\) and
  \(U^H_{B^2_a}\) be the unipotent subgroups of \(H\) with roots
  \(B^1_a \cup B^2_a\) and \(B^2_a\). Order the factors so that the
  indivisible roots in \(B^1_a \cup B^2_a\) are consecutive. Their product
  is the \(\Theta\)-stable group
  \[
  U^H_{B_a,x}(d, e) = \bigl\langle U^H_{b,x,d}\ (b \in B^1_a),\
  U^H_{c,x,e}\ (c \in B^2_a) \bigr\rangle
  \]
  at \(d = f(a)\), \(e = f(2a)\), since \(F_f = d\) on \(B^1_a\) and
  \(F_f = e\) on \(B^2_a\). The positive part of the decomposition becomes
  the product of these groups over the indivisible \(a \in \Phi(S, G)^+\),
  and likewise for the negative part. On the side of \(G\), Proposition
  7.3.12 gives the matching factors
  \(U^G_{a,x,f} = U^G_{a,x,d} \cdot U^G_{2a,x,e}\), with
  \(U^G_{2a,x,e} = 1\) if \(2a\) is not a root. Concavity gives
  \(e \le 2d\) when \(2a\) is a root, and so \(d = \infty\) whenever
  \(e = \infty\).

  Steinberg's analysis (*Endomorphisms of linear algebraic groups*, 1968,
  §8.2, cited by KP as [Ste68]) gives two cases for the \(\Theta\)-orbit of a
  root \(b \in B^1_a\). In case (1) the orbit consists of strongly orthogonal
  roots and the root groups commute. In case (2) the component of \(b\) is
  of type \(A_{2n}\), \(b_i + \theta(b_i)\) is a root in \(B^2_a\), and the
  groups \(U^H_i\) generated by \(U^H_{b_i}\) and \(U^H_{\theta(b_i)}\)
  commute with each other. In both cases \(U_a = (U^H_{B_a})^\Theta\), and
  \(U^H_{B^2_a}\) is central in \(U^H_{B_a}\) with commutative quotient.
  When \(2a\) is a root, the same analysis for the root \(2a\), whose fibre
  \(B^2_a\) is a \(\Theta\)-orbit, gives \(U_{2a} = (U^H_{B^2_a})^\Theta\).
- *Fixed points.* The decomposition is \(\Theta\)-equivariant, so
  \((H(K)_{x,F})^\Theta\) is the product of the fixed points of the
  factors. The torus factor gives \(Z_G(S)(K)_r\) by hypothesis 6. For the
  root factors the proof must show, for \(d = f(a)\) and \(e = f(2a)\),
  \[
  \bigl(U^H_{B_a,x}(d, e)\bigr)^\Theta = U^G_{a,x,d} \cdot U^G_{2a,x,e}.
  \qquad (\ast)
  \]
  KP's proof abbreviates this as \(U_{a,x,r} = (U^H_{B,x,r})^\Theta\) for
  every \(r\). It cannot be read with one common depth on \(B^1_a\) and
  \(B^2_a\). The valuation of the doubled root is twice that of \(a\) on
  \(U_{2a}(K)\) (Definition 6.1.2, axiom V4; for quasi-split
  \(\mathrm{SU}_3\), KP (3.2.3), printed p.149, PDF p.180, gives
  \(\varphi_a = \varphi_{2a}/2\) there). So a \(\Theta\)-fixed element of
  \(U^H_{B^2_a}\) at depth \(d\) lies in \(U^G_{2a,x,d}\) but in general not
  in \(U^G_{a,x,d}\), whose doubled-root part is \(U^G_{2a,x,2d}\).
  Moreover \(e\) is independent of \(d\). The equality \((\ast)\) follows
  from three steps.

  1. *The weighted comparison* \(U^G_{a,x,d} = (U^H_{B_a,x}(d, 2d))^\Theta\).
     At an ordinary depth \(d\), choose \(y \in A(S)\) with
     \(\langle x - y, a \rangle = d\). Moving from \(x\) to \(y\) shifts the
     depths of the roots in \(B^1_a\) by \(d\) and those in \(B^2_a\) by
     \(2d\). This reduces the claim to depth \((0, 0)\) at \(y\). There
     Proposition 7.3.12 gives \(U_{a,y,0} = U_a(K) \cap G(K)^0_y\), Theorem
     12.7.1(3) identifies this with
     \((U^H_{B_a}(K) \cap H(K)^0_y)^\Theta\), and Proposition 7.3.12 for
     \(H\) gives \(U^H_{B_a}(K) \cap H(K)^0_y = U^H_{B_a,y}(0, 0)\).
  2. *The doubled-root comparison*
     \(U^G_{2a,x,e} = (U^H_{B^2_a,x,e})^\Theta\), where \(U^H_{B^2_a,x,e}\)
     is the group generated by the \(U^H_{c,x,e}\), \(c \in B^2_a\). This is
     the same argument for the root \(2a\), translating by
     \(\langle x - y, 2a \rangle = e\).
  3. *Lifting.* Since \(e \le 2d\),
     \(U^H_{B_a,x}(d, e) = U^H_{B_a,x}(d, 2d) \cdot U^H_{B^2_a,x,e}\). The
     analogue of axiom V4 for \(H\) gives
     \(U^H_{B^2_a}(K) \cap U^H_{B_a,x}(d, 2d) = U^H_{B^2_a,x,2d}\), hence
     \(U^H_{B^2_a}(K) \cap U^H_{B_a,x}(d, e) = U^H_{B^2_a,x,e}\). Let \(u\) be
     a \(\Theta\)-fixed element of \(U^H_{B_a,x}(d, e)\). Its image in
     \(U^H_{B_a}(K)/U^H_{B^2_a}(K)\) is \(\Theta\)-fixed and lies in the
     image of \(U^H_{B_a,x}(d, 2d)\). The kernel \(U^H_{B^2_a,x,2d}\) of that
     map is commutative, and multiplication by \(|\Theta|\) is bijective on
     it. It is a closed subgroup of a vector group over \(K\): a
     \(\mathbb Z_p\)-module in characteristic \(0\) and of exponent \(p\)
     in characteristic \(p\), with \(p \nmid |\Theta|\). So
     \(H^1(\Theta, U^H_{B^2_a,x,2d}) = 0\), and the image lifts to a
     \(\Theta\)-fixed \(v \in U^H_{B_a,x}(d, 2d)\). Then
     \(v \in U^G_{a,x,d}\) by step 1. The element \(w = v^{-1} u\) is
     \(\Theta\)-fixed and lies in
     \(U^H_{B^2_a}(K) \cap U^H_{B_a,x}(d, e) = U^H_{B^2_a,x,e}\), so
     \(w \in U^G_{2a,x,e}\) by step 2. The reverse inclusion in \((\ast)\)
     follows from steps 1 and 2 and
     \(U^H_{B_a,x}(d, 2d) \subseteq U^H_{B_a,x}(d, e)\).

  At a strict depth \(r+\), steps 1 and 2 follow by taking increasing
  unions over \(s > r\), because fixed points commute with unions. For
  step 1, \(U^H_{B_a,x}(r+, (2r)+)\) is the union of the
  \(U^H_{B_a,x}(s, 2s)\), \(s > r\), as its elements have finitely many
  coordinates. Step 3 uses only \(e \le 2d\). If \(d = \infty\), then
  \(U^G_{a,x,\infty}\) and \(U^H_{B_a,x}(\infty, \infty)\) are trivial, and
  \((\ast)\) is step 2. Here \(e\) may still be finite, leaving the
  nontrivial factor \(U^G_{2a,x,e}\). If \(e = \infty\), then also
  \(d = \infty\) and both sides are trivial.
- *Models.* For \(f\) finite on \(\hat\Phi\), KP Theorem 8.5.2 gives the
  smooth models \(\mathcal G_{x,f}\) and \(\mathcal H_{x,F}\). The identity
  \(\mathcal G_{x,f} = (\mathcal H_{x,F})^\Theta\) follows from the equality
  of groups by Corollary 2.10.11.

The statement assumes of \(\iota\) only the properties in
`IsFixedPointEmbedding`. Part (3) of Theorem 12.7.1 for this \(\iota\)
follows from `FiniteGroupBuildingStatement` (module `FiniteGroupBuilding`,
with \(C = G\) and \(j\) the identity). That statement provides a map with
both properties that is unique among maps with `IsFixedPointEmbedding`.

## The Weil restriction \(R_{L/K}(G_L)\)

`tameWeilGroup F L G`, for an intermediate field \(L\) of
\(F^{\mathrm{sep}}/K\) finite over \(K\) and an affine group \(G\) of finite
type over \(K\), is \(H = R_{L/K}(G_L)\) =
`weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G)`.
`weilRationalPointsEquiv` identifies \(H(K)\) with \(G(L)\).

## Proposition 12.9.4

`MoyPrasadTameDescentStatement` asserts the following. Let \(F\) be a
nonarchimedean local field, \(K = F^{\mathrm{ur}}\), \(L \subseteq
F^{\mathrm{sep}}\) a finite Galois extension of \(K\) that is tamely
ramified (`IsTamelyRamifiedOverUnramifiedClosure F L`), \(\Theta =
\operatorname{Gal}(L/K)\), \(G\) connected reductive over \(K\), and
\(H = R_{L/K}(G_L)\). Let \(\theta : \Theta \to \operatorname{Aut} H\) and
\(c : G \to H\) satisfy

- `IsFixedPointRepresentation θ c`;
- on \(K\)-points, \(\theta(\sigma)\) is the conjugation of coefficients by
  \(\sigma\) on \(H(K) = G(L)\) (`rationalConjugate`);
- on \(K\)-points, \(c\) is the inclusion \(G(K) \subseteq G(L)\)
  (`rationalExtend`).

These are the action of \(\operatorname{Gal}(L/K)\) on \(R_{L/K}(G_L)\) and
the map \(G \to R_{L/K}(G_L)\) whose existence the module `WeilRestriction`
states (`WeilRestrictionGaloisFixedPointsStatement`). The conditions on
\(K\)-points determine \(\theta\) and \(c\): the \(K\)-points of the
connected reductive groups \(G\) and \(H\) over the infinite field \(K\) are
Zariski dense (Borel, *Linear Algebraic Groups*, Corollary 18.3), and \(H\)
is separated.

Let \(B_G\), \(B_H\) be building data over \(K\) with `hZG`, `hZH`, \(\rho\)
an action of \(\Theta\) on \(B(H)\) with `IsThetaBuildingAction`, \(\iota\) a
map with `IsFixedPointEmbedding BG BH c ρ emb`, and \(h\), \(f_0\), \(a\) as
in hypotheses 1 and 2 above. Let \(f : X^*(S) \to \tilde{\mathbb R}\) be
concave with \(f(0) > 0\), \(x \in A(S)\) and
\(Y = h\, H(K)_{a(x), F_f}\, h^{-1}\). The statement asserts the
conjunction of

- `IsFixedPointDescent F θ c (BG.depthMoyPrasad hZG x f) Y`: \(Y\) is
  \(\Theta\)-stable and \(G(K)_{x,f} = Y^\Theta\);
- if \(f\) takes no value \(\infty\) on \(\hat\Phi\),
  `HasFixedPointModel F θ c (BG.depthMoyPrasad hZG x f) Y`: there is a
  smooth model of \(H\) with \(\mathcal O_K\)-points \(Y\), and for each such
  model \(\mathcal H\) the action of \(\Theta\) extends to \(\mathcal H\) and
  \(\mathcal H^\Theta\) is a smooth model of \(G\) with
  \(\mathcal O_K\)-points \(G(K)_{x,f}\).

The hypotheses 3, 4 and 6 of Proposition 12.8.5, cyclicity of \(\Theta\) and
the centrality hypothesis are not assumed. They hold in this situation, and
the proof has to establish them (see below).

**Relation to KP's statement.** KP take \(T\) to be the \(K\)-torus of \(G\)
containing \(S\) such that \(T_L\) is a maximal \(L\)-split torus of
\(G_L\), and \(x \in A(S) \subset A(T_L)\), the apartment of \(T_L\) in
\(B(G_L) = B(H)\). Here the torus enters as \(h S_H h^{-1}\), the maximal
\(K\)-split torus of \(H\) containing \(c(S)\); it corresponds to \(T_L\).
It is unique: the centralizer of \(c(S)\) in \(H\) is
\(R_{L/K}(Z_G(S)_L)\), a torus because \(Z_G(S)\) is one, and a torus has a
single maximal split subtorus. Consequently the group \(Y\) does not depend
on the choice of \((h, f_0, a)\). Two choices differ by an element \(n\) of
the normalizer of \(S_H\) in \(H(K)\), which moves \(a(x)\), \(f_0\) and the
filtration together. Through \(H(K) = G(L)\) KP write \(Y\) as
\(G(L)_{x,F}\). The statement uses its description as a Moy–Prasad group of
\(H\) over \(K\). This is how KP's proof applies Proposition 12.8.5, and it
is the group whose model \(\mathcal H_{x,F}\) KP's model statement refers
to. As in KP §12.9.1, the valuation of \(K\) is used on \(L\) without
renormalization, so no ramification factor enters the depths. KP's
\(f\) takes values in \(\tilde{\mathbb R}\); as in Proposition 12.8.5, the
model clause is asserted for \(f\) finite on \(\hat\Phi\), the range of KP
§8.5.

**KP's proof** (printed p.465, PDF p.496) applies Proposition 12.8.5.
\(Z = Z_G(S)\) is a maximal torus of \(G\) because \(G\) is quasi-split, and
\(T\) is its maximal \(L\)-split subtorus. The restriction
\(\Phi(Z, G) \to \Phi(S, G)\) is surjective with fibres the
\(\operatorname{Gal}(K^s/K)\)-orbits and factors through \(\Phi(T, G)\).
The map \(\Phi(Z, G) \to \Phi(T, G)\) is surjective with fibres the
\(\operatorname{Gal}(K^s/L)\)-orbits. Hence \(\Phi(T, G) \to \Phi(S, G)\) is
surjective with fibres the \(\operatorname{Gal}(L/K)\)-orbits (hypothesis 4).
Under \(G \to H\), \(Z\) is identified with the \(\Theta\)-fixed points of
the centralizer of \(S\) in \(H\). The other hypotheses of 12.8.5 hold as
follows.

- \(\Theta\) is cyclic: \(L/K\) is totally ramified and tame, because the
  residue field of \(K\) is algebraically closed, and such Galois groups are
  cyclic (KP Remark 12.8.4(1): "It is known that \(\Theta\) is cyclic").
- \(T\) is \(\Theta\)-stable (hypothesis 3): \(\theta(t)\) fixes \(c(S)\)
  pointwise, so it maps the unique maximal \(K\)-split torus containing
  \(c(S)\) to itself.
- The centrality hypothesis: the centre of \(G\) maps into the centre
  \(R_{L/K}(Z(G)_L)\) of \(H\).
- The torus filtration (hypothesis 6). KP's proof states the identification
  of \(Z\) with the fixed points as groups. The equality of filtrations at
  \(r = f(0) > 0\) needs a further argument. Put \(R = R_{L/K}(Z_L)\), the
  centralizer of \(T\) in \(H\), and \(n = [L : K]\), which is prime to
  \(p\). For an ordinary depth \(r > 0\):
  - The inclusion \(Z(K)_r \subseteq (R(K)_r)^\Theta\) is functoriality of
    the minimal congruent filtration (KP Proposition B.10.10) along
    \(Z \to R\).
  - Conversely let \(t \in Z(K)\) with image in \(R(K)_r\). The norm
    \(R \to Z\) composed with \(Z \to R\) is the \(n\)-th power map, so
    \(t^n \in Z(K)_r\) by functoriality.
  - Every character of \(Z\) over a splitting field extends to one of
    \(R\), and \(R(K)_r\) lies in the standard filtration
    \(R(K)^{\mathrm{std}}_{0+}\). (For \(r > 0\),
    \(R(K)^{\mathrm{mc}}_r \subseteq R(K)^{\mathrm{mc}}_{0+} = R(K)_0 \cap
    R(K)^{\mathrm{std}}_{0+}\) by KP Lemma B.10.11.) So all character values
    of \(t\) are principal units and \(t^{p^k} \to 1\).
  - Choose \(0 \le b < n\) with \(b p^k \equiv 1 \pmod n\) and
    \(n a = 1 - b p^k\). Then \(t = (t^n)^a (t^{p^k})^b\) lies in the open
    subgroup \(Z(K)_r\) for large \(k\).

  A strict depth \(r+\), \(r \ge 0\), follows by taking the union over
  \(s > r\). At \(\infty\) both sides are trivial.
