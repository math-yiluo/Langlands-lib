# Exactness, Frobenius reciprocity and conjugation for covered standard Levis of GL

Module `Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics`, namespace
`Langlands.KazhdanPatterson`.

For the normalized functors between covered standard Levi subgroups of a cover of
\(\mathrm{GL}_r(F)\), defined in `Langlands.Covering.KazhdanPatterson.CoverStandardFamily` —
induction \(i^K_I=\)`kpLeviInduction σ D hn hIK` and Jacquet restriction
\(r^K_J=\)`kpLeviJacquet σ D hn hJK` between \(\widetilde M_I=\)`kpStandardLevi σ I` and
\(\widetilde M_K\) — this module records exactness, two consequences of Frobenius
reciprocity, and properties of the conjugate \({}^g\rho\) of a representation. They are the
basic properties of Bernstein–Zelevinsky 1977, 2.3 (exactness and adjointness of the
functors), as they are used in the proof of their Theorem 2.9.

## Sources

- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic
  groups. I*, Ann. Sci. ENS (4) 10 (1977), 441–472, Proposition 2.3 (a), (b), printed
  p. 446 (PDF p. 7): the functors \(i_{G,M}\) and \(r_{M,G}\) are exact, and \(r_{M,G}\)
  is left adjoint to \(i_{G,M}\) (Frobenius reciprocity
  \(\mathrm{Hom}(\pi,i(\rho))\cong\mathrm{Hom}(r(\pi),\rho)\)). Section 2.6, printed
  p. 447 (PDF p. 8), uses conjugation along chosen Weyl representatives to define
  association of cuspidal data.
- E. Kaplan and D. Szpruch, *A note on the representation theory of central extensions of
  reductive p-adic groups*, Comm. Algebra 51 (2023), 4363–4371, §3, printed pp. 4368–4369
  (PDF pp. 7–8). The normalized parabolic functors on a finite central extension are
  exact and satisfy the same adjunction. Conjugation transport along a lift of a fixed
  group element is independent of the lift.

The functor lemmas follow from the Library's generic standard-family framework
(`Langlands.Representation.Aubert.General`). The Jacquet lemmas assume that each compact
subset of the relevant lifted radical lies in a compact subgroup. Induction exactness
assumes continuity of the relevant Levi projection.

## Conventions

`F : Type u` is a nonarchimedean local field, `σ : CentralTwoCocycle (GeneralLinear r F)
(rootsOfUnity n F)`, `D : LocalSplitData (projection σ)` and `hn : (n : F) ≠ 0`. Every
statement involving representations of the cover installs `D.topology` on `σ.Extension`
(`letI`). For a group `G`, subgroups `M`, `N`, an element `g` and
`hg : ∀ x, x ∈ N ↔ g⁻¹ * x * g ∈ M`, `Aubert.General.conjugationFunctor g hg` sends a
smooth representation `A` of `M` to its conjugate \({}^gA(x)=A(g^{-1}xg)\) on `N`.

## Conjugation

In a topological group `G`, the module constructs two isomorphisms and proves
invariance of irreducibility.

- `conjugationFunctorObjCongr`: equal conjugating elements give the same conjugate, up to the
  identity isomorphism (the membership proofs may differ).
- `conjugationFunctorObjIsoOfInvMulMem`: if `g` and `g'` both conjugate `M` onto `N` and
  `g⁻¹ * g' ∈ M`, then \({}^{g'}A\cong{}^{g}A\). Writing \(g'=gm\) with \(m\in M\), this is
  the Library's composition isomorphism `conjugationFunctorCompIsoApp` for \({}^{g}({}^{m}A)\)
  followed by the inner isomorphism `conjugationFunctorInnerIso` \({}^{m}A\cong A\) (given by
  \(A(m)\)). This also applies to different lifts of the same element when the
  source subgroup contains the central kernel.
- `isIrreducible_conjugationFunctor_obj_iff`: \({}^gA\) is irreducible exactly when `A` is
  (`isIrreducible_comp_continuousMulEquiv_iff` for the conjugation equivalence
  `conjugationEquiv g hg`).

## The functors between covered standard Levis

For `J ⊆ K` and `I ⊆ K`:

- `kpLeviJacquet_mapsShortExactIntertwiners`: `r^K_J` is exact
  (`Derivative.Mirabolic.MapsShortExactIntertwiners`) if each compact subset of
  `(kpStandardUnipotent σ D hn J).subgroupOf (kpStandardLevi σ K)` lies in a compact
  subgroup (`Jacquet.Localization.IsLimitOfCompactSubgroups`). It is the Library's
  `Aubert.General.jacquetFunctor_mapsShortExactIntertwiners` for the decomposition
  `kpStandard_isSemidirectDecomposition_of_subset`.
- `kpLeviInduction_mapsShortExactIntertwiners`: `i^K_I` is exact if the Levi projection of
  `kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK` is continuous. It is
  `Aubert.General.normalizedInductionFunctor_map_isShortExact`, with the compact open
  subgroups of the nonarchimedean group `M̃_K` cofinal
  (`Aubert.General.compactOpenCofinal_of_nonarchimedean`), applied after the pullback along
  `M̃_I ≃ M̃_I ∩ M̃_K` built into `kpLeviInduction`.
- `kpLeviJacquet_nontrivial_of_map_ne_zero`: under the same hypothesis on the lifted
  radical as in the Jacquet exactness lemma, a smooth representation `Y` of `M̃_K` with a nonzero intertwiner
  `Y → i^K_I ρ` has a nonzero Jacquet module `r^K_I Y`. This is Frobenius reciprocity in the
  form `Aubert.General.FirstAdjointness.nontrivial_jacquet_of_map_ne_zero`; the modulus
  hypothesis it needs follows from the compact subgroup containment by
  `Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups`.
- `kpLeviInduction_nonempty_iso_of_isIrreducible_jacquet`: under the same hypothesis, if
  `r^K_I Y` is irreducible and `Y` has nonzero intertwiners into `i^K_I ρ` and into
  `i^K_I ρ'` with `ρ`, `ρ'` irreducible, then `i^K_I ρ ≅ i^K_I ρ'`. By Frobenius reciprocity
  each intertwiner gives a nonzero map from the irreducible `r^K_I Y` to an irreducible
  representation, hence an equivalence
  (`Aubert.General.FirstAdjointness.equivalenceOfIrreducibleJacquet`); so `ρ` and `ρ'` are
  equivalent and the induced representations are isomorphic.
