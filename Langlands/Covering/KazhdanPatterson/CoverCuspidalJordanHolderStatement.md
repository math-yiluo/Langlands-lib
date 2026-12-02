# Associated cuspidal data in covered standard Levis of GL give the same Jordan–Hölder factors

Module `Langlands.Covering.KazhdanPatterson.CoverCuspidalJordanHolderStatement`,
namespace `Langlands.KazhdanPatterson`. Statement
`KPLeviCuspidalJordanHolderStatement.{u} : Prop`; nothing is proved here.

It states, for every covered standard Levi subgroup \(\widetilde M_K\)
of a cover of \(\mathrm{GL}_r(F)\), the implication (i) ⇒ (iii) of
Bernstein–Zelevinsky Theorem 2.9: representations induced from
associated cuspidal data have the same Jordan–Hölder factors, counted
with multiplicity. Together with the implications (iv) ⇒ (i) and
(i) ⇒ (ii) of the same theorem, which
`KPLeviCuspidalTheoryStatement` (module
`Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryStatements`)
states, this gives all of Theorem 2.9 (a) for covers.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472
  (literature id `bernstein-zelevinsky-1977-induced-i`).
  - Theorem 2.9 (a), printed p. 448 (PDF p. 9): for irreducible cuspidal
    \(\rho\) of \(M\) and \(\rho'\) of \(N\), with
    \(\pi=i_{G,M}(\rho)\), \(\pi'=i_{G,N}(\rho')\), the conditions
    (i) \(M\sim N\) and \(\rho\sim\rho'\), (ii)
    \(\mathrm{Hom}(\pi,\pi')\ne0\), (iii) \(\mathrm{JH}(\pi)=
    \mathrm{JH}(\pi')\), (iv) \(\mathrm{JH}(\pi)\cap\mathrm{JH}(\pi')
    \ne\emptyset\) are equivalent. Association is defined in 2.6,
    printed p. 447 (PDF p. 8): \(\rho'\cong w(\rho)\) for a Weyl element
    \(w\) with \(w(M)=N\). \(\mathrm{JH}\) is the collection of
    Jordan–Hölder factors with multiplicities.
  - The proof of (i) ⇒ (iii), 2.14–2.17, printed pp. 449–450 (PDF
    pp. 10–11): 2.16 (1) treats the case \(l(M)=2\), where the
    additive function \(l'\) of 2.14 (the sum of the lengths of the
    Jordan–Hölder series of Jacquet modules along Levi subgroups
    associated to \(M\)) takes the value 2 on \(\pi\) and \(\pi'\), and
    compares them by means of the nonzero morphisms of 2.15; 2.16 (2)
    and Lemma 2.17 reduce the general case to it by a chain of
    elementary maps, each inside a Levi subgroup \(L\) in which
    \(l(M)=2\), and transitivity of induction. For
    \(\mathrm{GL}_n\) an elementary map is a transposition of two
    neighbouring blocks (printed p. 450).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), 4363–4371 (literature id
  `kaplan-szpruch-2023-central-extensions`), §3, printed p. 4369
  (PDF p. 8): Bernstein–Zelevinsky 2.8 and 2.9 hold for finite central
  extensions, with the conjugation functor attached to a lift of a Weyl
  element, which does not depend on the lift.

The statement is a **derived** formulation: it is the cited
implication applied to the reductive group \(M_K\) (a standard Levi
subgroup of \(\mathrm{GL}_r\)) and transported to its preimage
\(\widetilde M_K\) in the cover, as Kaplan–Szpruch do for a general
finite central extension.

## Hypotheses and notation

The statement quantifies over

- `F : Type u` with `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`;
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`, the cover \(\widetilde G=\)`σ.Extension`;
- `D : LocalSplitData (projection σ)`, whose topology `D.topology` and
  topological group structure `D.isTopologicalGroup` are installed on
  `σ.Extension`;
- `hn : (n : F) ≠ 0`.

Sets of simple roots are `Finset (Fin (r - 1))`. The module
`Langlands.Covering.KazhdanPatterson.CoverStandardFamily` defines the
covered standard Levi \(\widetilde M_I=\)`kpStandardLevi σ I` (the full
preimage of the standard Levi subgroup of \(\mathrm{GL}_r(F)\)),
normalized induction \(i^K_I=\)`kpLeviInduction σ D hn hIK` from
\(\widetilde M_I\) to \(\widetilde M_K\) for `hIK : I ⊆ K`, cuspidality
`IsKPStandardCuspidal σ D hn I` (all normalized Jacquet modules along
proper standard parabolics of \(\widetilde M_I\) vanish:
quasicuspidality in the sense of Bernstein–Zelevinsky 2.4), and
`KPWeylAssociate σ I J g` (the projection of `g` to
\(\mathrm{GL}_r(F)\) is a permutation matrix).
`Aubert.General.conjugationFunctor g hg` is the conjugate
\({}^g\rho(x)=\rho(g^{-1}xg)\), where `hg` proves
`∀ x, x ∈ M̃_{I'} ↔ g⁻¹ * x * g ∈ M̃_I`, that is,
\(\widetilde M_{I'}=g\widetilde M_I g^{-1}\). Representations are smooth
complex representations in universe `u` (`SmoothRep.{0, u, u} ℂ`).

`HaveSameJordanHolderFactors A B` (module
`Langlands.Representation.Filtration.ObjectDefinitions`) holds for two
representations `A`, `B` of the same group when they have finite
composition series of the same length whose simple factors match, up
to isomorphism, under a permutation of the indices: the Jordan–Hölder
factors agree with multiplicities. It is applied to the underlying
representations `SmoothRep.toRep.obj` of the two induced smooth
representations of \(\widetilde M_K\).

## `KPLeviCuspidalJordanHolderStatement`

For `K I I' : Finset (Fin (r - 1))` with `hIK : I ⊆ K` and
`hI'K : I' ⊆ K`, smooth representations `ρ` of \(\widetilde M_I\) and
`ρ'` of \(\widetilde M_{I'}\): if `ρ` is irreducible and
`IsKPStandardCuspidal σ D hn I ρ`, and some `g ∈ kpStandardLevi σ K`
with `KPWeylAssociate σ I I' g` and `hg : ∀ x, x ∈ M̃_{I'} ↔
g⁻¹ * x * g ∈ M̃_I` satisfies `ρ' ≅ (conjugationFunctor g hg).obj ρ`,
then

`HaveSameJordanHolderFactors (SmoothRep.toRep.obj ((kpLeviInduction σ D hn hIK).obj ρ)) (SmoothRep.toRep.obj ((kpLeviInduction σ D hn hI'K).obj ρ'))`,

that is, \(i^K_I\rho\) and \(i^K_{I'}\rho'\) have the same
Jordan–Hölder factors with multiplicities. The existence of finite
composition series is part of the conclusion.

The hypotheses are those of part 4 of `KPLeviCuspidalTheoryStatement`.
Weyl elements of \(M_K\) carrying \(M_I\) onto \(M_{I'}\) are
represented by lifts `g ∈ M̃_K` of permutation matrices; for
\(\mathrm{GL}_r\) the permutation matrices represent the Weyl group.
The cuspidality and irreducibility of `ρ'` are not assumed: they follow
from those of `ρ` and the isomorphism.

## Generality

The statement holds for every covered standard Levi
\(\widetilde M_K\), including `K = Finset.univ`, for which
\(\widetilde M_K\) is the whole cover, and for representations that need
not be genuine. Cuspidality is quasicuspidality without an admissibility
hypothesis: irreducible representations of covers are admissible
(Kaplan–Szpruch Theorem 3.3), so for irreducible representations it is
the cuspidality of Bernstein–Zelevinsky. The cocycle is any central
two-cocycle with coefficients in the `n`-th roots of unity with an open
local splitting.
