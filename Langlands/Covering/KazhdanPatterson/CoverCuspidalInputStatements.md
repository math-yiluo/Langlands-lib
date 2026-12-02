# The geometric lemma and the cuspidal splitting inside covered standard Levis of GL

Module `Langlands.Covering.KazhdanPatterson.CoverCuspidalInputStatements`,
namespace `Langlands.KazhdanPatterson`. Statements
`KPLeviCuspidalGeometricLemmaStatement.{u} : Prop` and
`KPLeviCuspidalSplittingStatement.{u} : Prop`; nothing is proved here.

These are the two cover-specific inputs of the Bernstein–Zelevinsky
argument for the cuspidal support of representations induced from
cuspidal ones (Theorems 2.8 and 2.9 of Bernstein–Zelevinsky), read
inside every covered standard Levi subgroup of a cover of
\(\mathrm{GL}_r(F)\): the geometric lemma applied to a cuspidal
representation, and the splitting of cuspidal representations from
induced ones.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472
  (literature id `bernstein-zelevinsky-1977-induced-i`).
  - Theorem 2.4, printed p. 447 (PDF p. 8): (a) every smooth
    representation \(\pi\) decomposes as \(\pi=\pi_c\oplus\pi_{c^\perp}\)
    with \(\pi_c\) quasicuspidal and \(\pi_{c^\perp}\) without nonzero
    quasicuspidal subquotients; (b) if \(\pi\) is admissible and a
    cuspidal \(\omega\) lies in \(\mathrm{JH}(\pi)\), then \(\pi\) has a
    submodule and a quotient isomorphic to \(\omega\); (d) for a proper
    standard Levi \(M\) and any smooth \(\rho\) of \(M\),
    \(\pi=i_{G,M}(\rho)\) has \(\pi_c=0\).
  - Lemma 2.11 and the Geometrical Lemma 2.12, printed p. 448 (PDF
    p. 9): for standard Levis \(M,N\) the functor
    \(r_{N,G}\circ i_{G,M}\) is glued from the functors
    \(F_w=i_{N,N'}\circ w\circ r_{M',M}\), \(w\in W^{M,N}\) (the
    minimal double coset representatives), with
    \(M'=M\cap w^{-1}(N)\) and \(N'=w(M)\cap N\); all functors are
    normalized.
  - Corollary 2.13, printed p. 449 (PDF p. 10): for quasicuspidal
    \(\rho\) the functors with \(M'\ne M\) vanish, and for \(M\sim N\)
    the composite is glued from \(w(\rho)\),
    \(w\in W(M,N)/W_M\).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), 4363–4371 (literature id
  `kaplan-szpruch-2023-central-extensions`), §3: Theorem 2.4 of
  Bernstein–Zelevinsky holds for finite central extensions (printed
  p. 4368, PDF p. 7), the geometric lemma and Lemma 2.12 hold for them,
  with the conjugation functor attached to a lift of a Weyl element
  (printed p. 4369, PDF p. 8), and the category of smooth
  representations splits into the supercuspidal and the induced part
  (Theorem 3.9 (1), printed p. 4370, PDF p. 9).

Both statements are **derived** formulations: they are the cited
results specialized to the covered standard Levi subgroups of a cover of
\(\mathrm{GL}_r\), with the description of the graded pieces made
explicit in the form used for cuspidal representations.

## Common hypotheses

Both statements quantify over

- `F : Type u` with `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`;
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`, the cover \(\widetilde G=\)`σ.Extension`;
- `D : LocalSplitData (projection σ)`, whose topology `D.topology` is
  installed on `σ.Extension` (the geometric lemma also installs the
  topological group structure `D.isTopologicalGroup`);
- `hn : (n : F) ≠ 0`.

All representations are smooth complex representations in universe
`u`. Sets of simple roots are `Finset (Fin (r - 1))`; the module
`Langlands.Covering.KazhdanPatterson.CoverStandardFamily` defines the
covered standard Levi \(\widetilde M_I=\)`kpStandardLevi σ I`, normalized
induction \(i^K_I=\)`kpLeviInduction σ D hn hIK` and normalized Jacquet
restriction \(r^K_J=\)`kpLeviJacquet σ D hn hJK` between covered standard
Levis (`I, J ⊆ K`), cuspidality `IsKPStandardCuspidal σ D hn I`
(the normalized Jacquet module along every proper standard parabolic of
\(\widetilde M_I\) is zero, quasicuspidality in the sense of
Bernstein–Zelevinsky), and `KPWeylAssociate σ I J g` (the projection
of `g` to \(\mathrm{GL}_r(F)\) is a permutation matrix).
`Aubert.General.conjugationFunctor g hg` is the conjugate
\({}^g\rho(x)=\rho(g^{-1}xg)\) on \(g\widetilde M_I g^{-1}\), where `hg`
proves `∀ x, x ∈ M̃_J ↔ g⁻¹ * x * g ∈ M̃_I`.

## `KPLeviCuspidalGeometricLemmaStatement`

For `I J K` with `hIK : I ⊆ K`, `hJK : J ⊆ K`, and every
`ρ : SmoothRep ℂ (kpStandardLevi σ I)` with
`IsKPStandardCuspidal σ D hn I ρ` (no irreducibility is assumed), there
are `m : ℕ`, a finite filtration
`s : ObjectRepFiltration (r^K_J (i^K_I ρ)).obj m`, a set of indices
`full : Finset (Fin m)` and elements `g : Fin m → σ.Extension` such that,
writing \(\mathrm{gr}_j\) for the actual smooth graded quotient
`s.smoothGradedObject j`:

1. for `j ∈ full`: `g j ∈ M̃_K`, `g j` lifts a permutation matrix, and
   there is `hg : ∀ x, x ∈ M̃_J ↔ (g j)⁻¹ * x * g j ∈ M̃_I` with
   \(\mathrm{gr}_j\cong{}^{g_j}\rho\);
2. for `j ∉ full`: either \(\mathrm{gr}_j\) is zero (`Subsingleton`), or
   there are `J' ⊂ J` with `J'.card = I.card`, `g j ∈ M̃_K` lifting a
   permutation matrix, and `hg : ∀ x, x ∈ M̃_{J'} ↔ (g j)⁻¹ * x * g j ∈
   M̃_I` with \(\mathrm{gr}_j\cong i^J_{J'}({}^{g_j}\rho)\);
3. for `j, j' ∈ full`, `(g j)⁻¹ * g j' ∈ M̃_I` implies `j = j'`;
4. for every `h ∈ M̃_K` lifting a permutation matrix with
   `∀ x, x ∈ M̃_J ↔ h⁻¹ * x * h ∈ M̃_I`, there is `j ∈ full` with
   `(g j)⁻¹ * h ∈ M̃_I`.

Conditions 1, 3 and 4 say that `j ↦ g j M̃_I` is a bijection from
`full` onto the left cosets modulo \(\widetilde M_I\) of the lifts
\(h\in\widetilde M_K\) of permutation matrices with
\(\widetilde M_J=h\widetilde M_I h^{-1}\).

### Correspondence with the source

Bernstein–Zelevinsky 2.12 inside the reductive group \(M_K\), transported
to the cover as in Kaplan–Szpruch §3, gives a filtration of
\(r^K_J(i^K_I\rho)\) with graded pieces
\(F_w(\rho)=i^J_{J\cap w(I)}\bigl(w\,r^I_{I\cap w^{-1}(J)}(\rho)\bigr)\),
one for each minimal double coset representative \(w\) of
\(W_J\backslash W_K/W_I\). Cuspidality of \(\rho\) kills the pieces with
\(I\cap w^{-1}(J)\ne I\). If \(w(I)\subseteq J\), then \(w\) maps the
simple roots `I` onto a set `J' = w(I)` of simple roots inside `J`, of the
same cardinality, and the piece is \(i^J_{J'}({}^{w}\rho)\); it is
\({}^w\rho\) when \(J'=J\). The full pieces, \(w(I)=J\), are indexed by
\(W_K(M_I,M_J)/W_I\) (2.13 (c) inside \(M_K\)). In the statement \(w\) is
replaced by a lift `g j ∈ M̃_K` of a permutation matrix representing it,
and the index set \(W_K(M_I,M_J)/W_I\) by the cosets of condition 4. The
order of the filtration and the elements `g j` attached to zero pieces
are not specified. Kaplan–Szpruch note that the conjugation functor does
not depend on the chosen lift; the statement records one lift for each
piece.

## `KPLeviCuspidalSplittingStatement`

The conjunction of:

1. **Exclusion.** For `K J'` with `hJ'K : J' ⊂ K`, every smooth
   `θ` of \(\widetilde M_{J'}\) and every irreducible `τ` of
   \(\widetilde M_K\) with `IsKPStandardCuspidal σ D hn K τ`, `τ` is not
   a subquotient (`SmoothRep.IsSubquotient`) of
   \(i^K_{J'}(\theta)\). This is Bernstein–Zelevinsky 2.4 (a) and (d): by
   (d) the quasicuspidal summand of \(i^K_{J'}\theta\) is zero, so by (a)
   it has no nonzero quasicuspidal subquotient, while `τ` is a nonzero
   quasicuspidal representation. Kaplan–Szpruch Theorem 3.9 (1) is the
   splitting for covers.
2. **Quotient extraction.** For `K` and smooth `X ω` of
   \(\widetilde M_K\) with `X.HasFiniteLength`, `ω` irreducible with
   `IsKPStandardCuspidal σ D hn K ω`, and `ω` a subquotient of `X`, there
   is a surjective intertwiner `X ⟶ ω`. This is the quotient half of
   Bernstein–Zelevinsky 2.4 (b), stated for representations of finite
   length instead of admissible ones; a representation of finite length
   of a cover is admissible because irreducible representations are
   (Kaplan–Szpruch Theorem 3.3, printed p. 4368).

## Generality

The statements hold for every covered standard Levi
\(\widetilde M_K\), including \(\widetilde M_{\text{univ}}\), the whole
cover, and for representations that need not be genuine. The cocycle
is any central two-cocycle with coefficients in the `n`-th roots of
unity with an open local splitting; the cited results are stated for all
finite central extensions of reductive groups.
