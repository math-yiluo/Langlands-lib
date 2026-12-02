# Parabolic geometry and the basic cuspidal theory of covered standard Levis of GL

Module `Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements`,
namespace `Langlands.KazhdanPatterson`. Statements
`KPLeviParabolicGeometryStatement.{u} : Prop`,
`KPLeviParabolicStagesStatement.{u} : Prop` and
`KPLeviCuspidalTheoryStatement.{u} : Prop`; nothing is proved here.

They state, for every covered standard Levi subgroup \(\widetilde M_K\)
of a cover of \(\mathrm{GL}_r(F)\), the facts that Bernstein and
Zelevinsky use about parabolic functors (their 2.3) and the basic
theorems on representations induced from cuspidal ones (their 2.5, 2.8
and 2.9): the topological properties of the parabolic subgroups,
transitivity of the parabolic functors, existence of a cuspidal datum,
finite length, and the two implications of Theorem 2.9 that link a
common irreducible subquotient, association, and a nonzero intertwiner.
They are stated inside every \(\widetilde M_K\), and not only in the
whole cover, because the Bernstein–Zelevinsky argument for equality of
Jordan–Hölder factors of associated inductions (their 2.16) runs inside
Levi subgroups of semisimple rank one over the inducing Levi.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472
  (literature id `bernstein-zelevinsky-1977-induced-i`).
  - Proposition 2.3, printed p. 446 (PDF p. 7): the normalized functors
    \(i_{G,M}\), \(r_{M,G}\) are exact, \(r_{M,G}\) is left adjoint to
    \(i_{G,M}\), and for \(N<M<G\),
    \(i_{G,M}\circ i_{M,N}=i_{G,N}\) and
    \(r_{N,M}\circ r_{M,G}=r_{N,G}\). The proof uses that the unipotent
    radical \(U\) is a limit of compact subgroups, that \(G\) is compact
    modulo \(P\), and that \(G\) is unimodular.
  - Theorem 2.5, printed p. 447 (PDF p. 8): every irreducible
    \(\omega\) embeds into \(i_{G,M}(\rho)\) for some standard \(M\) and
    some irreducible cuspidal \(\rho\) of \(M\).
  - Theorem 2.8, printed pp. 447–448 (PDF pp. 8–9): for an irreducible
    cuspidal \(\rho\) of \(M\), \(i_{G,M}(\rho)\) has finite length.
  - Theorem 2.9 (a), printed p. 448 (PDF p. 9): for irreducible cuspidal
    \(\rho\) of \(M\) and \(\rho'\) of \(N\), with
    \(\pi=i_{G,M}(\rho)\), \(\pi'=i_{G,N}(\rho')\), the conditions
    (i) \(M\sim N\) and \(\rho\sim\rho'\), (ii)
    \(\mathrm{Hom}(\pi,\pi')\ne0\), (iii) \(\mathrm{JH}(\pi)=
    \mathrm{JH}(\pi')\), (iv) \(\mathrm{JH}(\pi)\cap\mathrm{JH}(\pi')
    \ne\emptyset\) are equivalent. Association is defined in 2.6,
    printed p. 447 (PDF p. 8): \(\rho'\cong w(\rho)\) for a Weyl element
    \(w\) with \(w(M)=N\).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), 4363–4371 (literature id
  `kaplan-szpruch-2023-central-extensions`), §3: the properties of
  Bernstein–Zelevinsky 2.3 (exactness, adjointness, transitivity with
  respect to inclusion of standard Levi subgroups) hold for finite
  central extensions (printed p. 4368, PDF p. 7), irreducible
  representations are admissible (Theorem 3.3, same page), and
  Bernstein–Zelevinsky 2.8 and 2.9 hold for them (printed p. 4369,
  PDF p. 8), with the conjugation functor attached to a lift of a Weyl
  element, which does not depend on the lift.

All three statements are **derived** formulations: they are the cited
results applied to the reductive groups \(M_K\) (standard Levi
subgroups of \(\mathrm{GL}_r\)) and transported to their preimages
\(\widetilde M_K\) in the cover, as Kaplan–Szpruch do for a general
finite central extension.

## Common hypotheses and notation

Each statement quantifies over

- `F : Type u` with `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`;
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`, the cover \(\widetilde G=\)`σ.Extension`;
- `D : LocalSplitData (projection σ)`, whose topology `D.topology` is
  installed on `σ.Extension` (`KPLeviCuspidalTheoryStatement` also
  installs the topological group structure `D.isTopologicalGroup`, which
  the conjugation functor needs);
- `hn : (n : F) ≠ 0`.

Sets of simple roots are `Finset (Fin (r - 1))`. The module
`Langlands.Covering.KazhdanPatterson.CoverStandardFamily` defines the
covered standard parabolic \(\widetilde P_I=\)`kpStandardParabolic σ I`
and Levi \(\widetilde M_I=\)`kpStandardLevi σ I` (full preimages of the
standard parabolic and Levi subgroups of \(\mathrm{GL}_r(F)\)), the
lifted unipotent radical \(\widetilde U_I=\)`kpStandardUnipotent σ D hn
I`, the decomposition
`kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK` of
\(\widetilde P_I\cap\widetilde M_K\) as \((\widetilde M_I\cap
\widetilde M_K)\ltimes(\widetilde U_I\cap\widetilde M_K)\) inside
\(\widetilde M_K\) for `hIK : I ⊆ K`, normalized induction
\(i^K_I=\)`kpLeviInduction σ D hn hIK` and normalized Jacquet
restriction \(r^K_I=\)`kpLeviJacquet σ D hn hIK`, cuspidality
`IsKPStandardCuspidal σ D hn I` (all normalized Jacquet modules along
proper standard parabolics of \(\widetilde M_I\) vanish:
quasicuspidality in the sense of Bernstein–Zelevinsky 2.4), and
`KPWeylAssociate σ I J g` (the projection of `g` to
\(\mathrm{GL}_r(F)\) is a permutation matrix). Intersections with
\(\widetilde M_K\) are subgroups of \(\widetilde M_K\) by
`Subgroup.subgroupOf`, with the subspace topology.
`Aubert.General.conjugationFunctor g hg` is the conjugate
\({}^g\rho(x)=\rho(g^{-1}xg)\), where `hg` proves
`∀ x, x ∈ M̃_J ↔ g⁻¹ * x * g ∈ M̃_I`, that is,
\(\widetilde M_J=g\widetilde M_I g^{-1}\). Representations are smooth
complex representations in universe `u` (`SmoothRep.{0, u, u} ℂ`).

## `KPLeviParabolicGeometryStatement`

The conjunction of:

1. for `I ⊆ K`, the quotient \((\widetilde P_I\cap\widetilde M_K)
   \backslash\widetilde M_K\) is compact: `CompactSpace
   (Induction.LeftQuotient ((kpStandardParabolic σ I).subgroupOf
   (kpStandardLevi σ K)))`, the quotient by the right-coset relation of
   module `Langlands.Group.LeftQuotient`;
2. for `I ⊆ K`, \(\widetilde U_I\cap\widetilde M_K\) is a limit of
   compact subgroups in the sense of
   `Jacquet.Localization.IsLimitOfCompactSubgroups` (module
   `Langlands.Representation.Jacquet.LocalizationExactnessStatement`):
   every compact subset lies in a compact subgroup;
3. for `hIK : I ⊆ K`, the Levi projection
   `(kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK).projection`
   from \(\widetilde P_I\cap\widetilde M_K\) to \(\widetilde M_I\cap
   \widetilde M_K\) is continuous;
4. for any `I J` and any `g : σ.Extension` with `KPWeylAssociate σ I J
   g` and `∀ x, x ∈ M̃_J ↔ g⁻¹ * x * g ∈ M̃_I`, `J.card = I.card`.

Parts 1 and 2 are the two topological facts named in the proof of
Bernstein–Zelevinsky 2.3, for the reductive group \(M_K\), lifted to
the cover: \(\widetilde P_I\cap\widetilde M_K\) is the full preimage of
the parabolic subgroup \(P_I\cap M_K\) of \(M_K\), so its quotient is
homeomorphic to \((P_I\cap M_K)\backslash M_K\), which is compact; and
\(\widetilde U_I\) is the image of \(U_I\) under its canonical splitting,
and \(U_I\cap M_K\) is a union of compact open subgroups. Part 3 is the
continuity of the Levi projection of a parabolic subgroup, used to
inflate representations from the Levi. Part 4 says that conjugate
standard Levi subgroups have the same number of simple roots: \(M_I\)
is a product of \(r-|I|\) blocks, and the number of blocks is a
conjugation invariant (for example, it is the rank of the centre).

## `KPLeviParabolicStagesStatement`

For `I ⊆ J ⊆ K` (proofs `hIJ`, `hJK`):

1. `kpLeviJacquet σ D hn hJK ⋙ kpLeviJacquet σ D hn hIJ ≅
   kpLeviJacquet σ D hn (hIJ.trans hJK)`, that is,
   \(r^J_I\circ r^K_J\cong r^K_I\);
2. `kpLeviInduction σ D hn hIJ ⋙ kpLeviInduction σ D hn hJK ≅
   kpLeviInduction σ D hn (hIJ.trans hJK)`, that is,
   \(i^K_J\circ i^J_I\cong i^K_I\);

each as the existence (`Nonempty`) of a natural isomorphism of functors
between categories of smooth representations in universe `u`. This is
Bernstein–Zelevinsky 2.3 (c) inside \(M_K\), for the normalized
functors, as stated for covers by Kaplan–Szpruch (printed p. 4368).

## `KPLeviCuspidalTheoryStatement`

A *cuspidal datum* in \(\widetilde M_K\) is a pair `(I, ρ)` with
`I ⊆ K` and `ρ` an irreducible smooth representation of
\(\widetilde M_I\) with `IsKPStandardCuspidal σ D hn I ρ`. For every
`K`, the conjunction of:

1. **Existence** (Bernstein–Zelevinsky 2.5). Every irreducible smooth
   `τ` of \(\widetilde M_K\) is a subrepresentation
   (`SmoothRep.IsSubrepresentation`: an injective intertwiner) of
   \(i^K_I\rho\) for some cuspidal datum `(I, ρ)` in
   \(\widetilde M_K\).
2. **Finite length** (2.8). For every cuspidal datum `(I, ρ)` in
   \(\widetilde M_K\), \(i^K_I\rho\) has finite length
   (`SmoothRep.HasFiniteLength`).
3. **Common subquotient implies association** (2.9 (iv) ⇒ (i)). If an
   irreducible `τ` of \(\widetilde M_K\) is a subquotient
   (`SmoothRep.IsSubquotient`) of both \(i^K_I\rho\) and
   \(i^K_{I'}\rho'\) for cuspidal data `(I, ρ)` and `(I', ρ')` in
   \(\widetilde M_K\), then there is `g ∈ M̃_K` with
   `KPWeylAssociate σ I I' g` and `hg : ∀ x, x ∈ M̃_{I'} ↔ g⁻¹ * x * g ∈
   M̃_I` such that `ρ' ≅ (conjugationFunctor g hg).obj ρ`.
4. **Association gives an intertwiner** (2.9 (i) ⇒ (ii)). If `(I, ρ)`
   is a cuspidal datum in \(\widetilde M_K\), `I' ⊆ K`, `ρ'` is a
   smooth representation of \(\widetilde M_{I'}\), and some `g ∈ M̃_K`
   with `KPWeylAssociate σ I I' g` and `hg` as in 3 satisfies
   `ρ' ≅ (conjugationFunctor g hg).obj ρ`, then there are an intertwiner
   `f : i^K_I ρ ⟶ i^K_{I'} ρ'` and a vector `x` with
   `SmoothRep.hom f x ≠ 0`.

In 3 and 4, \(W_K(M_I,M_{I'})\), the Weyl elements of \(M_K\) carrying
\(M_I\) onto \(M_{I'}\), are represented by lifts `g ∈ M̃_K` of
permutation matrices; for \(\mathrm{GL}_r\) the permutation matrices
represent the Weyl group, and Kaplan–Szpruch (printed p. 4369) note that
the conjugation functor attached to a lift does not depend on the lift.
In 4 the cuspidality and irreducibility of `ρ'` are not assumed: they
follow from those of `ρ` and the isomorphism.

## Generality

The statements hold for every covered standard Levi
\(\widetilde M_K\), including `K = Finset.univ`, for which
\(\widetilde M_K\) is the whole cover, and for representations that need
not be genuine. Cuspidality is quasicuspidality without an admissibility
hypothesis: irreducible representations of covers are admissible
(Kaplan–Szpruch Theorem 3.3), so for irreducible representations it is
the cuspidality of Bernstein–Zelevinsky. The cocycle is any central
two-cocycle with coefficients in the `n`-th roots of unity with an open
local splitting.
