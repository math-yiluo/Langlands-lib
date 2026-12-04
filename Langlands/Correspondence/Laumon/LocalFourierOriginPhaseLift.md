# The finite-origin phase at `∞'` as a lisse lift

Module `Langlands.Correspondence.Laumon.LocalFourierOriginPhaseLift`, namespace
`Langlands.Henniart.Laumon`.

This module states Laumon's description of the monodromy at `∞'` of the Fourier transform of a
perverse complex that is lisse on `𝔾_m = A - {0}` and tame at `∞`, in the form of a lisse lift of
the local Fourier transform `F^(0,∞')` that is natural in the input:
`LocalFourierOriginPhaseLiftStatement`. It defines the two functors on which the statement is
built. The module states the comparison and does not prove it.

## Source

Laumon (1987), Proposition (2.3.3.1) (iii), printed p. 161, gives, functorially in a perverse
sheaf `K` on the affine line `A` that is lisse outside a finite set `S` of closed points, an
isomorphism of representations of the decomposition group `G_∞'` at `∞'` between the generic
stalk at `∞'` of the Fourier transform `𝓕ψ(K)` in degree `-1` and a sum of terms built from the
degree `-1` vanishing cycles `R⁻¹Φ` of the global kernel. For each `s ∈ S`, the term is the stalk
of these vanishing cycles at the point `(s, ∞')`, induced from the decomposition group of that
point to `G_∞'`; at a `k`-rational point `s`, such as the origin, that decomposition group is all
of `G_∞'` and the induction is trivial. The last term is the stalk at `(∞, ∞')`. Lemme (2.4.2.1),
printed p. 162, identifies these terms with local Fourier transforms. By (i), if the restriction
of `K` to the trait at `0` is `V₁[1]`, the extension by zero of a module `V` on the punctured
trait shifted by `[1]`, the term at `(0, ∞')` is `F^(0,∞')(V)`. By (iii), the term at `(∞, ∞')`
is `F^(∞,∞')` of the restriction of `K` to the punctured trait `η_∞`, and by (2.5.3), printed
pp. 165–167, `F^(∞,∞')` vanishes on tame modules.

When the restriction of `K` to the trait `T₀` at `0` is not a shifted extension by zero,
(2.4.2.1) (i) does not apply to it directly. The specialization triangle (SGA 7 XIII (1.4.2.2);
Fu (2014), Lemma 4.1 and its proof, pp. 112–113) is a distinguished triangle
`K' ⟶ K|_{T₀} ⟶ j₀! RΦ₀(K) ⟶` whose first term `K'` is pulled back from the closed point: it is
geometrically constant, with the arithmetic Galois action of the special stalk of `K`. Fu's
Lemma 4.1 applies the finite-origin Fourier kernel to this triangle and takes vanishing cycles at
`∞'`. The term coming from `K'` vanishes by Laumon's Théorème (1.3.1.2), printed p. 146 (the
universal local acyclicity of the Fourier kernel relative to the projection onto the compactified
line at `∞'`), so the term at `(0, ∞')` is that of `j₀! RΦ₀(K)`. For a perverse `K`, the generic
cone of the specialization triangle is `V[1]` for a lisse module `V` on the punctured trait
(`CurvePerverseOriginGenericConeStatement`), so `RΦ₀(K)` is `R⁻¹Φ₀(K)[1]` and
(2.4.2.1) (i) gives `F^(0,∞')(R⁻¹Φ₀(K))`. `LocalFourierOriginPhaseFromVanishingCyclesStatement`
(module `LocalFourierComparison`) is formulated in this way. For `S ⊆ {0}` and `K` tame at `∞`,
only the origin remains:

`𝓗⁻¹(𝓕ψ(K))|η'_∞' ≅ F^(0,∞')(R⁻¹Φ₀(K))`.

Laumon uses this in (2.5.6), printed p. 169, for `K = j_!F[1]`, where `j : 𝔾_m → A` is the
inclusion and `F` is lisse on `𝔾_m` and tame at `∞`.

## The functors

`T₀ = endTrait k .zero` is the henselian trait at the origin, `η₀ = puncturedEnd k .zero` its
generic point, `j₀ = puncturedEndToTrait k .zero` and `b = endTraitBase k : T₀ ⟶ Spec k` the
structure map.

- `originTraitShiftedRestriction k ℓ`: `K ↦ K|_{T₀}[-1]`, the derived pullback of a bounded
  constructible complex on `fourierLine k` along `endTraitToChart k .zero`, shifted by `[-1]`. It
  is defined as the source restriction `localFourierSourceRestriction ℓ .zeroInfinity` of the
  module `LocalFourierComparison` followed by the shift functor for `-1`;
  `originTraitShiftedRestriction_obj` records its value (by `rfl`).
- `originZeroExtensionInput k ℓ`: `V ↦ j₀! V`, the derived extension by zero of a lisse sheaf on
  `η₀`, placed in degree `0`. It is `lisseComplexFunctor` followed by the inclusion of bounded
  constructible complexes and `D((j₀)_!open⟦Λ⟧)`; `originZeroExtensionInput_obj` records that its
  value at `V` is the extension by zero of `localFourierInput ℓ V` (by `rfl`).

## The statement

`LocalFourierOriginPhaseLiftStatement` quantifies over finite fields `k`, primes `ℓ ≠ char k`,
nontrivial additive characters `ψ : k → Q̄ℓ`, compatible systems `S : LocalFourierSystem k`,
categories `C` (universes `v`, `w`), functors `K : C ⥤ Dᵇc(A)` and
`V : C ⥤ LocalFourierEndLisse k ℓ .zero`, and natural transformations

`q : K ⋙ originTraitShiftedRestriction k ℓ ⟶ V ⋙ originZeroExtensionInput k ℓ`.

Its hypotheses, for every object `X` of `C`, are:

1. the Weil realization of `K X` is perverse (`WeilComplex.IsCurvePerverse`);
2. every cohomology sheaf `curveCohomologySheaf ℓ _ (K X) n`, restricted to `gmOpen k`, is lisse;
3. `𝓗⁻¹(K X)|η_∞` is tame (`IsTameEndLisse` of `lineEndCohomologyFunctor k ℓ .infinity (-1)`);
4. there are a complex `P` on `Spec k` and a distinguished triangle
   `Lb^* P ⟶ K X|_{T₀}[-1] ⟶ j₀! V X ⟶ Lb^* P[1]` whose second arrow is `q X`.

Its conclusion is that
`K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)`,
that is `X ↦ 𝓗⁻¹(𝓕ψ(K X))|η'_∞'`, lifts the phase `.zeroInfinity` (Laumon's `F^(0,∞')`) on the
inputs `V` for the system `S` (`IsLocalFourierLisseLift`): the arithmetic monodromy of the
restriction is identified with the Fourier stalk of `V X`, compatibly with the Galois actions and
naturally in `X`.

`boundedConstructibleArithmeticFourier k ℓ ψ` is Laumon's `𝓕ψ(K) = Rpr'_!(pr^*K ⊗ Lψ(xx'))[1]`,
which carries the shift `[1]`; a perverse `K` thus has its transform's generic part at `∞'` in
degree `-1`.

## How the hypotheses encode Laumon's

Hypotheses 1 and 2 say that `K X` is perverse and lisse on `𝔾_m`, so that the only singular
point of `K X` at finite distance is `0`. On a curve a perverse complex lisse on `𝔾_m` has
`𝓗⁻¹` lisse on `𝔾_m` and `𝓗⁰` supported at `0`, so its restriction to `η_∞` is `𝓗⁻¹[1]`, and
hypothesis 3 is tameness of `K X` at `∞`.

Hypothesis 4 identifies the vanishing cycles of `K X` at `0` with `V X`. The complex `Lb^* P`
pulled back from `Spec k` is geometrically constant on `T₀`, with the arithmetic Galois action of
`P` (for `P` a Tate twist, for instance, Frobenius acts on it by a nontrivial scalar), and its
identity vanishing cycles vanish. So `q X` identifies the identity vanishing cycles of
`K X|_{T₀}[-1]` with `V X`, placed in degree `0`; equivalently, `R⁻¹Φ₀(K X) ≅ V X` and the other
`RⁱΦ₀(K X)` vanish. In the comparison itself, the pulled-back term is removed only after the
finite-origin Fourier kernel is applied: the vanishing cycles at `∞'` of the transformed term
vanish by Laumon's Théorème (1.3.1.2), as in the proof of Fu's Lemma 4.1 above. The map `q X` has
the shape of the morphisms `R(K)[-1] ⟶ Y` along which
`LocalFourierChartFunctorialComparisonStatement` (module `LocalFourierOriginPhaseInputs`) compares
the global vanishing cycles with the local ones.

Two cases:

- For `K = j_!F[1]` with `F` lisse on `𝔾_m`, the restriction `K|_{T₀}[-1]` is `j₀!(F|η₀)`, so
  one can take `V = F|η₀`, `q` invertible and `P = 0`. This is Laumon's hypothesis
  `π^*K ≅ V₁[1]` in (2.4.2.1) (i).
- For a perverse `K`, the specialization triangle `Lb^* Li^* K ⟶ K|_{T₀} ⟶ j₀! C ⟶` of
  `TraitSpecializationTriangleStatement` (module `TraitSpecialization`; SGA 7 XIII (1.4.2.2),
  Fu (2014), Lemma 4.1) has generic cone `C ≅ V[1]` with `V` lisse on `η₀` by
  `CurvePerverseOriginGenericConeStatement` (module `LocalFourierOriginPhaseInputs`). After the
  shift `[-1]` it is a triangle as in hypothesis 4 with `P = Li^* K[-1]`.

The statement asks for `q` to be natural, so that the lift is natural in `X`. The source
category `C` is arbitrary, so the statement applies to any family of inputs with a functorial
choice of `q`.
