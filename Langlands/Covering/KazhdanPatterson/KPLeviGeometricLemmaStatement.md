# The geometric lemma inside covered standard Levis of GL

Module `Langlands.Covering.KazhdanPatterson.KPLeviGeometricLemmaStatement`,
namespace `Langlands.KazhdanPatterson`. Statement
`KPLeviGeometricLemmaStatement.{u} : Prop`; nothing is proved here.

This is the geometric lemma of Bernstein and Zelevinsky for the covers
of \(\mathrm{GL}_r(F)\), in the form of Kaplan, Lapid and Zou,
Proposition 5.7, for arbitrary smooth inducing representations, read
inside a covered standard Levi subgroup \(\widetilde M_K\). It
describes the normalized Jacquet module of a normalized parabolically
induced representation by a finite filtration whose graded pieces are
induced from conjugates of Jacquet modules of the inducing
representation.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group
  over a non-archimedean local field*, Represent. Theory 27 (2023),
  1041–1087 (literature id `kaplan-lapid-zou-2023-classification`),
  §5.5, printed p. 1071 (PDF p. 31). For compositions \(\beta\) and
  \(\gamma\) of \(r\), with block ends \(t_1<\dots<t_{k-1}\) and
  \(u_1<\dots<u_{l-1}\), they define
  \(W_{\beta,\gamma}=\{w\in W_r : w(i)<w(i+1)\text{ for }
  i\notin\{t_1,\dots,t_{k-1}\},\ w^{-1}(j)<w^{-1}(j+1)\text{ for }
  j\notin\{u_1,\dots,u_{l-1}\}\}\). Proposition 5.7 (citing
  Bernstein–Zelevinsky, Theorem 5.2): the functor
  \(r_{(r),\gamma}\circ i_{\beta,(r)}\) from genuine smooth
  representations of \(\widetilde G_\beta\) to those of
  \(\widetilde G_\gamma\) is glued from the functors
  \(i_{w(\beta)\cap\gamma,\gamma}\circ w\circ
  r_{\beta,\beta\cap w^{-1}(\gamma)}\), \(w\in W_{\beta,\gamma}\). The
  functors \(i\) and \(r\) are the normalized parabolic functors of
  their §5.1.
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472
  (literature id `bernstein-zelevinsky-1977-induced-i`).
  - Lemma 2.11 and the Geometrical Lemma 2.12, printed p. 448 (PDF
    p. 9): for standard Levis \(M,N\) and
    \(w\in W^{M,N}\) (the minimal representatives of
    \(W_N\backslash W/W_M\)), with \(M'=M\cap w^{-1}(N)\) and
    \(N'=w(M)\cap N\), the functor \(r_{N,G}\circ i_{G,M}\) is glued from
    \(F_w=i_{N,N'}\circ w\circ r_{M',M}\): for an ordering
    \(w_1,\dots,w_k\) of \(W^{M,N}\) every \(F(\rho)\) has a filtration
    \(0=\tau_0\subseteq\tau_1\subseteq\dots\subseteq\tau_k=F(\rho)\)
    with \(\tau_i/\tau_{i-1}\cong F_{w_i}(\rho)\).
  - Theorem 5.2 with §§5.1–5.4, printed pp. 459–461 (PDF pp. 20–22):
    the general form for an \(l\)-group with finitely many orbits, from
    which 2.12 follows.
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), 4363–4371 (literature id
  `kaplan-szpruch-2023-central-extensions`), §3, printed p. 4369
  (PDF p. 8): the geometric lemma holds for finite central extensions,
  with the conjugation functor attached to a lift of a Weyl element,
  which does not depend on the lift.

The statement is a **derived** formulation: it is the cited result
specialized to the covered standard Levi subgroups of a cover of
\(\mathrm{GL}_r\), read inside \(\widetilde M_K\) instead of the whole
cover, for representations that need not be genuine, with the Weyl
element replaced by an explicit lift and the Levi subgroups
\(M'\) and \(N'\) described as covered standard Levis.

## Hypotheses

The statement quantifies over

- `F : Type u` with `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`;
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`, the cover \(\widetilde G=\)`σ.Extension`;
- `D : LocalSplitData (projection σ)`, whose topology `D.topology` and
  topological group structure `D.isTopologicalGroup` are installed on
  `σ.Extension`;
- `hn : (n : F) ≠ 0`;
- sets of simple roots `I J K : Finset (Fin (r - 1))` with
  `hIK : I ⊆ K` and `hJK : J ⊆ K`;
- a smooth complex representation
  `ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)`. No cuspidality,
  irreducibility, admissibility or genuineness is assumed.

The module `Langlands.Covering.KazhdanPatterson.CoverStandardFamily`
defines the covered standard Levi \(\widetilde M_I=\)`kpStandardLevi σ I`
(the preimage of the block-diagonal Levi \(M_I\) of \(\mathrm{GL}_r(F)\)
whose blocks are joined by the simple roots in `I`), normalized
induction \(i^K_I=\)`kpLeviInduction σ D hn hIK` along
\(\widetilde P_I\cap\widetilde M_K\), and normalized Jacquet restriction
\(r^K_J=\)`kpLeviJacquet σ D hn hJK` along
\(\widetilde P_J\cap\widetilde M_K\).
`KPLeviMinimalReps I J K` (module
`Langlands.Covering.KazhdanPatterson.KPLeviDoubleCosets`) is the finite
type of permutations \(w\) of `Fin r` that increase on each `I`-block,
whose inverses increase on each `J`-block, and that preserve every
`K`-block: the minimal representatives of
\(W_J\backslash W_K/W_I\), which is Kaplan–Lapid–Zou's
\(W_{\beta,\gamma}\) for \(\beta,\gamma\) the compositions of `I`
and `J`, intersected with \(W_K\). `permutation r F w` is the permutation
matrix sending \(e_j\) to \(e_{w(j)}\).
`Aubert.General.conjugationFunctor g hg` is the conjugate
\({}^g\tau(x)=\tau(g^{-1}xg)\), on \(\widetilde N=g\widetilde M g^{-1}\),
of a representation \(\tau\) of \(\widetilde M\), where `hg` proves
`∀ x, x ∈ Ñ ↔ g⁻¹ * x * g ∈ M̃`.

## Assertion

There are `m : ℕ`, a finite filtration
`s : ObjectRepFiltration (r^K_J (i^K_I ρ)).obj m` of
`(kpLeviJacquet σ D hn hJK).obj ((kpLeviInduction σ D hn hIK).obj ρ)`,
and a bijection `e : Fin m ≃ KPLeviMinimalReps I J K` such that for every
`j : Fin m`, writing \(w\) for the permutation `(e j).val` and
\(\mathrm{gr}_j\) for the smooth graded quotient
`s.smoothGradedObject j`, there are `Iw Jw : Finset (Fin (r - 1))` with
`hIw : Iw ⊆ I`, `hJw : Jw ⊆ J`, and `g : σ.Extension` with

1. `g ∈ kpStandardLevi σ K` and `projection σ g = permutation r F w`;
2. `∀ x, x ∈ M̃_Iw ↔ x ∈ M̃_I ∧ g * x * g⁻¹ ∈ M̃_J`, that is
   \(\widetilde M_{I_w}=\widetilde M_I\cap g^{-1}\widetilde M_J g\), the
   covered Levi of \(M_I\cap w^{-1}M_J w\);
3. a proof `hg : ∀ x, x ∈ M̃_Jw ↔ g⁻¹ * x * g ∈ M̃_Iw`, that is
   \(\widetilde M_{J_w}=g\widetilde M_{I_w}g^{-1}\), the covered Levi of
   \(wM_Iw^{-1}\cap M_J\), and an isomorphism of smooth representations
   of \(\widetilde M_J\)
   \[
     \mathrm{gr}_j\;\cong\;i^J_{J_w}\bigl({}^g\bigl(r^I_{I_w}\rho\bigr)\bigr),
   \]
   in Lean `(kpLeviInduction σ D hn hJw).obj ((conjugationFunctor g hg).obj
   ((kpLeviJacquet σ D hn hIw).obj ρ))`.

Clauses 1–3 determine `Iw` and `Jw`, since a covered standard Levi
determines its set of simple roots. Mathematically, for \(w\) as above
the blocks of \(M_I\cap w^{-1}M_Jw\) are the intersections of the
`I`-blocks with the preimages of the `J`-blocks, so \(I_w\) consists
of the roots \(c\in I\) whose two coordinates \(w\) sends into one
`J`-block, the set that `vanishingRoots I J w` defines, and \(J_w\) is
the set `conjugateRoots (vanishingRoots I J w) w` of roots joining two
coordinates whose preimages under \(w\) lie in one \(I_w\)-block. The
value of `kpLeviRepresentative σ I J K w` is a lift of \(w\) as in
clause 1.

### Correspondence with the source

Read inside the reductive group \(M_K\), with \(M=M_I\) and \(N=M_J\),
Bernstein–Zelevinsky 2.12 and Kaplan–Lapid–Zou 5.7 give a filtration
of \(r^K_J(i^K_I\rho)\) whose subquotients, in a suitable order of
\(W^{M_I,M_J}\cap W_K\), are
\(F_w(\rho)=i^J_{N'}(w\,r^I_{M'}\rho)\) with
\(M'=M_I\cap w^{-1}M_Jw\) and \(N'=wM_Iw^{-1}\cap M_J\). In the
statement the index set is `KPLeviMinimalReps I J K` through the
bijection `e`, \(M'\) and \(N'\) are the covered standard Levis
\(\widetilde M_{I_w}\) and \(\widetilde M_{J_w}\) characterized by
clauses 2 and 3, and the functor \(w\) is the conjugation by a lift
`g ∈ M̃_K` of the permutation matrix of \(w\); by Kaplan–Szpruch it
does not depend on the lift. The filtration is an existence statement
about the given \(\rho\): the order of the pieces is not specified, and
the functoriality in \(\rho\) of the filtration and of the isomorphisms,
which Bernstein–Zelevinsky include in "glued", is not asserted.

The inducing representation is arbitrary. When `ρ` is cuspidal
(`IsKPStandardCuspidal σ D hn I ρ`), the pieces with \(I_w\ne I\)
vanish, which is the situation of `KPLeviCuspidalGeometricLemmaStatement`
in `Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements`.

## Generality

The statement holds for every covered standard Levi
\(\widetilde M_K\), including `K = Finset.univ`, for which
\(\widetilde M_K\) is the whole cover. The cocycle is any central
two-cocycle with coefficients in the `n`-th roots of unity with an open
local splitting, and the representations need not be genuine; the cited
results hold for all finite central extensions of reductive groups.
