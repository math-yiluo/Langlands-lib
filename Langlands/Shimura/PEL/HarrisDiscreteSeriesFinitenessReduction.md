# Finiteness of the Harris discrete series from three `(𝔤, K_∞)`-module inputs

Module `Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction`.

`HarrisDiscreteSeriesFinitenessStatement` (module
`Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction`) asks for finitely many
representations `Q i : RealRepresentation D C` such that every packet member
(`IsPacketMember D C ρ μ χ P`: essentially discrete series, central character `χ⁻¹`,
infinitesimal character of the contragredient coefficient) is
`RealRepresentation.IsEquivalent` to some `Q i`. This file states three propositions
about the Harris pair `(𝔤, K_∞) = D.archimedeanPair C` and proves that together they
imply the finiteness statement. It does not prove the three propositions.

Throughout, `G = G(ℝ)` is `AlgebraInvolution.Points D.rationalInvolution ℝ`,
`K_∞ = D.archimedeanCentralizer C` is the centralizer of Kottwitz's `h₀` (it contains
the real centre), `𝔤 = D.complexLieAlgebra`, and a `(𝔤, K_∞)`-module is a complex vector
space with a representation `ρ` of `K_∞` and a Lie algebra action `π` of `𝔤` satisfying
the Library's `HarishChandraPair.IsGKModule` for `D.archimedeanPair C`, with
`IsIrreducibleGKModule` and `IsAdmissibleGKModule` (module
`Langlands.Representation.Archimedean.GKModule`).

## The three inputs

* `HarrisGKFinitenessStatement D C` (Harish-Chandra's finiteness theorem). For every
  function `κ` on the centre `Z(𝔤)` of `U(𝔤)` there are finitely many irreducible
  admissible `(𝔤, K_∞)`-modules `V i` (`i : Fin m`) such that every irreducible
  admissible `(𝔤, K_∞)`-module `M` on which each `z ∈ Z(𝔤)` acts by `κ z`
  (`UniversalEnvelopingAlgebra.lift ℂ πM z = κ z • 1`) is isomorphic to some `V i` by a
  linear isomorphism compatible with `K_∞` and `𝔤`. Source: Wallach, *Real reductive
  groups I* (1988), Theorem 5.5.6, printed pp. 155–156: up to equivalence there are only
  finitely many irreducible `(𝔤, K)`-modules with a given infinitesimal character.
  The modules are taken in the universe `h` of the representation spaces.
* `HarrisGKSubmoduleStatement D C`. For every `P : RealRepresentation D C` unitary on
  `|ν| = 1` (`IsUnitaryOnNormOne`) with a central character, there is an irreducible
  admissible `(𝔤, K_∞)`-module `M` with an injective linear map
  `M → P.finitePart.toSubmodule` intertwining `ρ_M` with `P.compactAction` and `π_M`
  with `P.lie`. For `G` connected modulo its centre this is part of Wallach,
  Theorem 3.4.11 (printed pp. 85–86): the `K`-finite vectors of an irreducible unitary
  representation form an irreducible `(𝔤, K)`-module.
* `HarrisGKDeterminationStatement D C`. If `P` and `Q` are unitary on `|ν| = 1`, have
  the same central character, and both receive injective intertwining maps from one
  irreducible `(𝔤, K_∞)`-module, then `P.IsEquivalent Q`, or there is a continuous
  linear isomorphism `e` with `e (P g x) = multiplierSign D g • Q g (e x)`, where
  `multiplierSign D g ∈ {1, -1}` is the sign of the multiplier `ν(g)`. Source: Wallach,
  Theorem 3.4.11, and Knapp–Vogan, *Cohomological induction and unitary
  representations* (1995), Theorem 0.6(b), printed p. 7: two irreducible unitary
  representations are unitarily equivalent if and only if they are infinitesimally
  equivalent; with Clifford theory for the subgroup `ν > 0` of index at most two.

The sign twist is needed. `K_∞` preserves the definite form `ψ(x, h₀(i) y)` up to the
factor `ν`, so it lies in `ν > 0`. When `G` contains elements with `ν < 0` (for
`E = ℚ`, `n = 2` and signature `(1,1)`), a representation and its twist by the sign of
`ν` have the same `K_∞`-finite vectors with the same actions of `K_∞` and `𝔤`, and they
need not be equivalent.

The statement `HarrisDiscreteSeriesFinitenessReductionStatement D C ρ` is the
implication from the three inputs to `HarrisDiscreteSeriesFinitenessStatement D C ρ`,
for the same universes `u v w a h`.

## Helper results

* `lift_intertwines`: a linear map `f` with `f ∘ πM X = πV X ∘ f` for all `X ∈ 𝔤`
  satisfies `f ∘ lift πM z = lift πV z ∘ f` for every `z ∈ U(𝔤)`. Proof: the elements
  `z` with this property form a subalgebra `S` containing `ι(𝔤)`; the lift of
  `ι : 𝔤 → S` composed with the inclusion `S → U(𝔤)` is the identity by
  `UniversalEnvelopingAlgebra.hom_ext`, so every `z` lies in `S`.
* `eq_of_smul_one_eq_smul_one`: on a nonzero space, `a • 1 = b • 1` forces `a = b`.
* `multiplierSign`, `multiplierSign_ne_zero`: the sign of `ν(g)` as a complex number.
* `isEquivalent_of_twist_of_twist`: if `P` and `Q` are both equivalent to `R` after the
  sign twist, by `e₁` and `e₂`, then `e₂⁻¹ ∘ e₁` is an equivalence of `P` with `Q`
  (the two nonzero factors cancel).
* `nontrivial_of_isIrreducibleCoefficient`: the coefficient space `ℂ ⊗_L W` of an
  irreducible coefficient is nonzero, since otherwise its subrepresentation lattice
  would be trivial, contradicting `IsSimpleOrder`.

## Proof of `harrisDiscreteSeriesFinitenessReduction`

1. If there is no packet member, `m = 0` works. Otherwise fix a packet member `P₀`.
2. **Common infinitesimal character.** For `z ∈ Z(𝔤)` let `κ z` be the scalar given by
   `HasDualInfinitesimalCharacter` for `P₀`. For another packet member `P`, the scalar
   `c` for `P` satisfies `c • 1 = κ z • 1` on the dual of `ℂ ⊗_L W` (both are the action
   of `z` on the contragredient coefficient), and this dual is nonzero, so `c = κ z`
   and `lift P.lie z = κ z • 1`.
3. Apply the finiteness input to `κ`, giving `V i` for `i : Fin m`. Say that a packet
   member `P` *contains* `V i` if there is an injective linear map
   `V i → P.finitePart.toSubmodule` intertwining `K_∞` and `𝔤`.
4. **Every packet member contains some `V i`.** The submodule input gives `M` inside
   `P.finitePart`; by `lift_intertwines` and injectivity, `Z(𝔤)` acts on `M` by `κ`;
   the finiteness input gives `M ≅ V i`, and composing gives `V i → P.finitePart`.
5. Two packet members containing the same `V i` satisfy the hypotheses of the
   determination input (with central character `χ⁻¹` and the module `V i`), so they
   are equivalent or equivalent after the sign twist.
6. **Two representatives per index.** For each `i` choose `Q₁ i` containing `V i`
   (or `P₀` if none does) and `Q₂ i` containing `V i` and not equivalent to `Q₁ i`
   (or `P₀` if none exists). The family is `Fin.append Q₁ Q₂ : Fin (m + m) → _`.
   A packet member `P` containing `V i` is equivalent to `Q₁ i`, or else `Q₂ i` exists;
   then `P` and `Q₂ i` are both twisted-equivalent to `Q₁ i` by step 5, hence
   equivalent to each other by `isEquivalent_of_twist_of_twist`.

The discrete-series hypothesis enters only through unitarity on `|ν| = 1`; the
square-integrability of coefficients and the measure `μ` are not used.
