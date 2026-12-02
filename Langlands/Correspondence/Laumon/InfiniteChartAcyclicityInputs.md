# The inputs of the acyclicity statement on the chart at infinity

The module `Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs` splits
`Langlands.Henniart.Laumon.InfiniteFourierChartAcyclicityStatement` (module
`Langlands.Correspondence.Laumon.KernelAcyclicity`) into two propositions and states that they
imply it. It states three propositions and proves nothing.

The notation is that of `KernelAcyclicity` and its Markdown, section "The chart at infinity":
`k` is a finite field, `ℓ ≠ char k` a prime, `ψ : k → ℚ̄_ℓ = PadicAlgCl ℓ` an additive
character, `A` and `A'` the source and dual affine lines, `D` and `D'` their projective
completions, `K` a bounded constructible complex on `A` with coefficients
`Λ = Profinite.padicAlgClRingObj ℓ`, and `B̄_K[1]` the shifted extended kernel on `D × D'`.
`S_∞` is the henselian trait of `D'` at `∞'` and `s̄_∞'` the geometric point of the special
fibre of its strict chart (the Markdown of `KernelAcyclicity` writes it `s̄_∞`).

## The three parts of the statement at infinity

`InfiniteFourierChartAcyclicityStatement` asserts, for each finite field `k`:

1. the universal local acyclicity of the torsion kernel, `InfiniteFourierTorsionAcyclicity k`;
2. for every prime `ℓ ≠ char k`, character `ψ ≠ 1` and `K`, the vanishing of the special
   restriction of `B̄_K[1]` pulled back to the strict chart at `∞'`;
3. for the same `ℓ`, `ψ` and `K`, and every open `U ⊆ A` on which all cohomology sheaves of `K`
   are lisse, the vanishing of the vanishing cycles of `B̄_K[1]` on `U × s̄_∞'`.

The module states parts 1 and 3 as propositions of their own and states that they imply the
whole statement. Part 2 is not an input: it holds for every character `ψ`, the trivial one
included, because `B̄_K` is extended by zero across `D × ∞'`. Laumon uses this identity,
`(pr^*(a_!K) ⊗ L(x.x')[1]) | D × ∞' = 0`, in the proof of (2.3.3.1) (printed p. 161). This
module neither states nor proves part 2.

## Statements

| Declaration | Content | Source |
| --- | --- | --- |
| `InfiniteFourierTorsionAcyclicityStatement` | `InfiniteFourierTorsionAcyclicity k` for every finite field `k` in universe `u` | Katz–Laumon 1985, Théorème (2.4.4), printed p. 160, through the proof of Théorème (2.4.1), printed pp. 156–159, and Remarque (2.4.3), printed pp. 159–160; Laumon 1987, Théorème (1.3.1.2), printed p. 146 |
| `InfiniteFourierLisseVanishingStatement` | for every finite field `k`, prime `ℓ ≠ char k`, character `ψ ≠ 1`, bounded constructible `K` on `A` and open `U ⊆ A` such that `(U.ι)^*ᵃ[ℓ]` of `curveCohomologySheaf ℓ A K n` is an adic lisse sheaf (`IsAdicLisseSheaf`) for every `n : ℤ`, the derived pullback of `infiniteFourierChartVanishingCycles ℓ ψ K` along the inclusion of the open `infiniteFourierLisseSpecialOpen k U` (that is, `U × s̄_∞'`) is zero | Laumon 1987, Proposition (2.3.3.1)(i), printed p. 161 |
| `InfiniteFourierChartAcyclicityReductionStatement` | `InfiniteFourierTorsionAcyclicityStatement` and `InfiniteFourierLisseVanishingStatement` imply `InfiniteFourierChartAcyclicityStatement`, all in the same universe `u` | derived: the three parts of `InfiniteFourierChartAcyclicityStatement` listed above |

The sources are N. Katz and G. Laumon, *Transformation de Fourier et majoration de sommes
exponentielles*, Publ. Math. IHÉS 62 (1985), 361–418, and G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65
(1987), 131–210. Page numbers are those printed on the pages of the articles. For Katz–Laumon
this is the article's own pagination 145–202, used in its table of contents; the pages also
carry the pagination 361–418 of the citation, which is larger by 216 (so printed p. 160 is
p. 376 there).

## Notes on the statements

**The torsion statement.** `InfiniteFourierTorsionAcyclicityStatement` is the first conjunct of
`InfiniteFourierChartAcyclicityStatement`, quantified over all finite fields `k : Type u`. The
Markdown of `KernelAcyclicity` explains the torsion proposition: the zero extension of the
Artin–Schreier sheaf of `xx'` from `A × A'` to `A × D'`, with coefficients in a finite
commutative ring `T` in which `#k` is invertible, for a character `ψ : k → T` with `ψ(c) − 1` a
unit of `T` for some `c`, and universal local acyclicity of the projection to `D'`. Katz and
Laumon state this as Théorème (2.4.4): the projection `P¹ × A¹ → P¹` is universally strongly
locally acyclic relative to the Artin–Schreier sheaf of `xy` extended by zero. They obtain it
from the argument of their proof of Théorème (2.4.1), as recorded in Remarque (2.4.3); their
coefficient rings are finite local rings of residue characteristic `ℓ ≠ p`. Laumon quotes the
result as Théorème (1.3.1.2).

**The statement over the lisse locus.** `InfiniteFourierLisseVanishingStatement` is the second
part of the second conjunct of `InfiniteFourierChartAcyclicityStatement`. It has the same
binders, instance arguments (`Fact ℓ.Prime`, `Fact (ringChar k ≠ ℓ)`), hypotheses (`ψ ≠ 1` and
the lissity of the restrictions to `U` of all cohomology sheaves of `K`) and conclusion. The
published statement binds `Λ`, the strict trait map `ι` and the projection `f` with `let`; here
they are written out.

Laumon's Proposition (2.3.3.1)(i) concerns a perverse `K` and the open `U` where `K` is lisse,
that is, a lisse sheaf placed in degree `−1` on `U` (Laumon (2.3.1), printed p. 157). The
statement here allows any bounded constructible `K` whose cohomology sheaves are all lisse on
`U`, the form in `KernelAcyclicity`; Laumon's case is the one in which only `H^{−1}(K)` is
nonzero on `U`. The general case follows from that of a single lisse sheaf by dévissage on the
cohomology sheaves. Laumon derives (2.3.3.1)(i) from (1.3.1.2) applied with `A₁ = A'`,
`D₁ = D'` and `A₂ = A`. In the Library the torsion proposition concerns étale sheaves with
finite coefficients, while `vanishingCycles` is taken in the pro-étale setting with
coefficients `Λ`; `KernelAcyclicity` states no comparison between the two, so the two inputs
are separate propositions.

**The reduction.** `InfiniteFourierChartAcyclicityReductionStatement` is the implication from
the two propositions above to `InfiniteFourierChartAcyclicityStatement`, with the universe `u`
explicit. Its content beyond the two inputs is part 2 above, the vanishing of the special
restriction of the extended kernel at `∞'`.

## Instance settings

All three declarations are `Prop`-valued definitions in universe `u`, in the namespace
`Langlands.Henniart.Laumon`. Like `KernelAcyclicity`, the module switches off the
weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal`,
`CategoryTheory.sfbRegularAbSymmetric` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, and uses
`HasDerivedCategory.ofIsGrothendieckAbelian` as a local instance with priority `20000`. The
derived categories and the functors in the statements are therefore those of
`KernelAcyclicity`. Each declaration reports exactly the axioms `propext`, `Classical.choice`
and `Quot.sound`.
