# Relative transfer factors with a Weil-type group

Module `Langlands.Endoscopy.TransferFactor.WeilRelativeStatements`.

The structure and the four statements below belong to the namespace
`Langlands.Endoscopy.TransferFactor.Weil`. The module imports
[the relative factor statements with the correspondence restricted to tori](ToralRelativeStatements.md).
From that module it uses `Toral.IsTorusCorrespondence`, and from
[the relative factor statements](RelativeStatements.md) `IsStronglyRegularPoint`.

The module states, for a quasi-split group $G$ over a nonarchimedean local field $F$, the
same four properties of the factor
$\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$ and of the relative
factor $\Delta(\gamma_H,\gamma_G;\bar\gamma_H,\bar\gamma_G)$ as `ToralRelativeStatements`.
Both factors are defined in `Langlands.Endoscopy.TransferFactor.Relative` (`deltaZero`,
`IsRelativeFactorValue`). The two modules differ in two points of the fixed data. The
conditions on the map $q:W\to\Gamma=\mathrm{Gal}(K/F)$ here are the ones that the Weil group
$W_F$ satisfies. And the dual groups $\hat G$ and $\hat H$ are asked to be pinned connected
reductive groups, not only groups with a Γ-splitting.

Source: R. P. Langlands and D. Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), Theorem 3.7.A with the remark after its proof (p. 29),
Lemma 4.1.A and Lemma 4.1.C.

The module proves nothing. Each statement is a closed `Prop` that quantifies over all
the data.

## Definition

`Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH` collects the conditions
that LS §§1–3 put on the fixed data. It has these fields:

- `topologicalGroup`: $W$ is a topological group (`IsTopologicalGroup W`, for the topology
  `[TopologicalSpace W]` of the binders);
- `continuous`: $q$ is continuous for the Krull topology on $\Gamma$ (Mathlib's
  `krullTopology`);
- `denseRange`: $q$ has dense image (`DenseRange q`);
- `reductive`, `reductiveH`: $G$ and $H$ are connected reductive (`IsConnectedReductive`);
- `rational`: `dG`, `dH` and the splitting `dsc` of $G_{sc}$ are $F$-splittings
  (`IsRationalSplitting`);
- `correspondence`: `pair` and `art` satisfy `Toral.IsTorusCorrespondence`, the properties
  of the Langlands correspondence for tori used in LS §3.5, each stated for tori only;
- `dualG`: there are a torus embedding `jG`, simple root embeddings `x₀` and a pinned complex
  dual group `Ĝ : Cover.PinnedDualGroup dG.toSplitPinning.rootDatum dG.toSplitPinning.base
  L.toMatrixLGroup` (module `Langlands.Endoscopy.Cover.PinnedDualGroup`) such that
  - `s₀` is a pinned Weil section for `Ĝ` (`Cover.IsPinnedWeilSection`, for $q$ as a
    continuous homomorphism, by the field `continuous`);
  - `jG = Ĝ.torusEmbedding` and `x₀ = Ĝ.rootEmbedding`;
  - `s₀` is the section of ${}^LG=$ `L.group` that preserves the Γ-splitting `(jG, x₀)` of
    $\hat G$, and `jG` makes $\hat G$ dual to $G$ (`IsLGroupSplitting`, from
    `Langlands.Endoscopy.TransferFactor.EndoscopicGroup`);
  - `jG` and `jH` correspond under `ℓ` with $\xi(\hat B_H)\subseteq\hat B$
    (`IsCompatibleDualTori`).

  So $\hat G=$ `L.dual` is the image of the complex points of a connected reductive group over
  $\mathbb C$ with a pinning whose root datum is dual to that of $(G, dG)$.
- `dualH`: there are simple root embeddings `xH`, a proof `hH` that
  $\hat H=\mathcal H\cap(\mathrm{GL}_n(\mathbb C)\times\{1\})$, for $\mathcal H=$ `D.group`,
  is connected, and a pinned complex dual group `Ĥ` of `(dH.toSplitPinning.rootDatum,
  dH.toSplitPinning.base)` realized in the matrix L-group `⟨L.n, D.group, hH⟩`, such that
  `sH` is a pinned Weil section for `Ĥ`, `jH = Ĥ.torusEmbedding`, `xH = Ĥ.rootEmbedding`, and
  `sH` preserves the Γ-splitting `(jH, xH)` of $\hat H$ (`IsLGroupSplitting D.group dH q jH xH
  sH`). This makes $\mathcal H$ the L-group of $H$. The witness `hH` is only needed to form the
  matrix L-group. The connectedness also follows from the field `dual_eq` of
  `EndoscopicDatum`, which makes $\hat H$ a connected component.

The fields from `reductive` to `correspondence` are those of `Toral.IsQuasiSplitTransferData`,
with the same names and types. `Toral.IsQuasiSplitTransferData` has the field
`surjective : Function.Surjective q` where this structure has the first three fields. Its
fields `dualG` and `dualH` are the `IsLGroupSplitting` and `IsCompatibleDualTori` parts of
the fields of the same names here, without the pinned dual groups.

## Why the conditions on `q` differ

For a nonarchimedean local field $F$, the Weil group $W_F$ is the subgroup of
$\Gamma_F=\mathrm{Gal}(\bar F/F)$ of the elements that act on the residue field of $\bar F$
as an integral power of the Frobenius $x\mapsto x^{q_F}$. The map $W_F\to\Gamma_F$ is the
inclusion, and its image is dense (J. Tate, *Number theoretic background*, in *Automorphic
Forms, Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part II (1979), (1.4.1),
p. 6). $W_F$ carries the topology in which the inertia group $I_F$ is open, with its profinite
topology. For it, $W_F$ is a topological group and the inclusion is continuous. The image is not
all of $\Gamma_F$. An element of $\Gamma_F$ acts on the residue field through
$\Gamma_F/I_F\cong\hat{\mathbb Z}$, while the elements of $W_F$ act through
$W_F/I_F\cong\mathbb Z$, and $\mathbb Z\ne\hat{\mathbb Z}$. So the data of LS, with
$W=W_F$, satisfy `topologicalGroup`, `continuous` and `denseRange`, and they do not satisfy
`surjective`. The statements of `ToralRelativeStatements` therefore do not apply to $W_F$;
the statements below do.

## Why the dual groups are pinned

In LS, $\hat G$ and $\hat H$ are connected reductive complex groups with Γ-splittings. The
proof of Theorem 3.7.A uses this: the Tits representatives of Weyl elements in $\hat G$ and
their products (LS Lemma 2.1.A, Lemma 2.6.A), and the conjugacy of Γ-splittings under
$\hat G^\Gamma$ in (2.6.1)–(2.6.2). The condition `IsLGroupSplitting` alone fixes only the
torus $j(\hat T)$, its centralizer, the existence of nontrivial root homomorphisms exactly at
the coroots, the simple root homomorphisms and the section. It allows a dual group that is
not reductive. For example, take $G=H=\mathrm{SL}_2$ split over $F$, $n=3$, and
$\hat G=\{\mathrm{diag}(t,1,t^{-1})(1+aE_{12}+bE_{32}) : t\in\mathbb C^\times,\
a,b\in\mathbb C\}\cong\mathbb C^\times\ltimes\mathbb C^2$, a connected solvable group, with
$j(t)=\mathrm{diag}(t(\alpha^\vee),1,t(\alpha^\vee)^{-1})$, $x(c)=1+cE_{12}$ and trivial
section. The centralizer of $j(\hat T)$ is $j(\hat T)$, and $1+cE_{12}$, $1+cE_{32}$ are the
root homomorphisms at $\pm\alpha^\vee$. But no element of $\hat G$ conjugates $j(t)$ to
$j(t)^{-1}$, since $\hat G$ modulo its unipotent radical is the abelian group
$\mathbb C^\times$. So the Weyl reflection of $\alpha^\vee$ has no representative in
$\hat G$.

The fields `dualG` and `dualH` therefore also ask that $\hat G$ and $\hat H$ be the complex
points of pinned connected reductive groups (`Cover.PinnedDualGroup`), with the given
embeddings as their pinned torus and simple root embeddings and with the given sections as
pinned Weil sections. The geometric facts about such groups (centralizer of the torus, roots,
Tits representatives, braid relations) are separate statements in
`Langlands.Endoscopy.Cover.PinnedDualGroup`.

## Statements

All four statements quantify over $F$ (nonarchimedean local, with separable closure
$K$), the group $W$ with $q:W\to\Gamma$, the L-group `L` of $G$, an endoscopic datum `D`,
the groups $G$ and $H$, the simply connected cover datum `a₀` with its splitting `dsc`, the
splittings `dG`, `dH`, the map `ℓ`, `pair`, `art`, `jH`, `s₀`, `sH` and an absolute value `v`
of $F$ (used in $\Delta_{IV}$). Each assumes `Weil.IsQuasiSplitTransferData`. Apart from this
hypothesis, they read word for word as the statements of the same names in
`ToralRelativeStatements`.

- `DeltaZeroIndependenceStatement` (LS Theorem 3.7.A, with the remark "the factor
  $\Delta_0(\gamma_H,\gamma_G)$ is independent of these choices" after its proof). Fix a
  strongly regular $\gamma_G$ and a point $\gamma_H$. Let `c` and `c'` be two admissible sets
  of choices for $(\gamma_H,\gamma_G)$ (`IsQuasiSplitChoice`): the admissible embedding,
  a-data, χ-data, Borel subgroups and Γ-splittings. Then `deltaZero` takes the same value at
  `c` and `c'`.
- `RelativeFactorIndependenceStatement` (LS Theorem 3.7.A). For strongly regular
  $\gamma_G$ and $\bar\gamma_G$, any two values $r$, $r'$ of the relative factor
  (`IsRelativeFactorValue`, which allows any admissible choices for the two pairs) are
  equal.
- `RelativeFactorTransitivityStatement` (LS Lemma 4.1.A). For strongly regular
  $\gamma_G^1,\gamma_G^2,\gamma_G^3$,
  $\Delta(\gamma_H^1,\gamma_G^1;\gamma_H^2,\gamma_G^2)\,
  \Delta(\gamma_H^2,\gamma_G^2;\gamma_H^3,\gamma_G^3)
  =\Delta(\gamma_H^1,\gamma_G^1;\gamma_H^3,\gamma_G^3)$ for any values of the three
  relative factors.
- `DeltaZeroConjugacyStatement` (LS Lemma 4.1.C, quasi-split case). Fix a strongly
  regular $\gamma_G$. Suppose $\gamma_H'$ is stably conjugate to $\gamma_H$, that is
  $\gamma_H'=h\gamma_Hh^{-1}$ in $H(K)$, and $\gamma_G'=g\gamma_Gg^{-1}$ with
  $g\in G(F)$. Then `deltaZero` at admissible choices for $(\gamma_H,\gamma_G)$ equals
  `deltaZero` at admissible choices for $(\gamma_H',\gamma_G')$.

## Scope

- Only quasi-split $G$ is covered, as in `Relative`. The inner-form factor (LS §3.4),
  Corollary 4.1.B and the invariance under automorphisms of the endoscopic datum are not
  stated.
- The absolute value `v` used in $\Delta_{IV}$ is arbitrary, while LS use the normalized
  absolute value of $F$. The arguments of LS do not use the normalization.
- The properties in `Toral.IsTorusCorrespondence` are assumptions on the input `pair`. The
  Library does not construct the correspondence.
- The statements do not assert that admissible choices exist. Independence and
  transitivity are stated for the values that exist.
- The structures `IsQuasiSplitTransferData` of `RelativeStatements` and
  `Toral.IsQuasiSplitTransferData`, and the statements built on them, are unchanged. The
  first is unsatisfiable, as the Scope of `ToralRelativeStatements` shows at $T=\mu_4$. The
  constant group scheme $\mathbb Z$ over $F$ gives the same contradiction in every
  characteristic. Its cocharacter group is $0$, because $\mathbb G_m$ is connected, so
  `pairing` makes `pair` trivial on its only cochain. The character $n\mapsto\pi^n$ for a
  uniformizer $\pi$ of $F$ is Galois-fixed and asymmetric, with $W_{+\alpha}=W_{\pm\alpha}=W$.
  At $\gamma=1\in\mathbb Z$, `orbit` would then give $1=\zeta_\alpha(\pi)$ for every
  $\zeta_\alpha$ that is multiplicative on $F^\times$. This fails for an unramified character
  with $\zeta_\alpha(\pi)=-1$.
