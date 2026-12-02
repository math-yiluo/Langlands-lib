# Local induction of cardinality Swan conductors

`Langlands.Henniart.Laumon.CardinalSwanInductionStatement` is proved by
`cardinalSwanInduction`. Let \(K\) be a nonarchimedean local field of positive
characteristic, \(\Omega\) a separable closure, and \(E\) a finite intermediate
field with local-field realization `S`. For a discrete
\(\operatorname{Gal}(\Omega/E)\)-action \(A\) on a finite abelian group, the theorem
gives the different exponent \(\delta\) from
\(\mathfrak D_{E/K}=\mathfrak m_E^\delta\) and proves

\[
  \operatorname{sw}_K(\operatorname{CoInd} A)
   = f_{E/K}\bigl(\operatorname{sw}_E(A)+(\delta+1-e_{E/K})\log |A|\bigr).
\]

Here \(f_{E/K}\) and \(e_{E/K}\) are the residue degree and ramification index.
For \(F=K,E\), `absoluteCardinalSwan` integrates
\(\log(|A|/|A^{G_F^t}|)\) over positive \(t\), using the absolute upper
ramification groups. When \(F\) is a Laurent series field with its chosen
separable closure, this is `cardinalSwan` along the identity. The formula uses
finite abelian groups of arbitrary order, with open stabilizers.

## Proof

1. For a homomorphism \(j:H\to G\) and a normal subgroup \(P\) of \(G\),
   `coinducedActionFixedEquiv` evaluates a \(P\)-fixed equivariant function on
   representatives of the right cosets of \(j(H)P\). The representative values
   lie in \(A^{j^{-1}P}\). Every \(g\) decomposes as \(j(h)c r\), where \(c\) is
   the representative and \(r\in P\). Its function value is then the value
   at \(c\) acted on by \(h\). Changing the decomposition changes \(h\) by an
   element of \(j^{-1}P\), so the construction and evaluation are inverse.
   The cardinalities are \(|A^{j^{-1}P}|^{[G:j(H)P]}\) for the fixed elements
   and, for injective \(j\), \(|A|^{[G:j(H)]}\) for the full coinduction.
2. The finite discrete action has an open kernel, so it is cut out by a finite
   Galois extension of \(E\). Choose a finite Galois level \(M/K\) containing
   this extension and \(E\). The kernel of restriction to \(M\) over \(K\)
   lies in the image of the inducing group and is normal. Its conjugates
   therefore act trivially on the values of the coinduced functions.
3. For an action factoring at a finite level, any two subgroups with the same
   image at that level have the same fixed elements. The upper ramification
   group has the same image as `finiteLevelLowerGroup` at index
   \(i=\lceil\psi(t)\rceil\). For \(i\geq 1\) this index is constant on
   \((\varphi(i-1),\varphi(i)]\), of length \(|G_i|/|G_0|\) over \(K\), and
   the integrand vanishes once the finite lower groups are trivial.
   `absoluteCardinalSwan_eq_sum` proves integrability and the finite weighted
   sum by splitting the integral along these intervals.
4. Put \(J=\operatorname{Gal}(M/E)\) and \(G=\operatorname{Gal}(M/K)\).
   The lower groups satisfy \(J_i=J\cap G_i\). The fixed-element count
   gives the logarithmic codimension \([E:K]\log |A|-
   [G:JG_i]\log |A^{J_i}|\) for the \(i\)-th summand over \(K\). The identities
   \([G:JG_i]|G_i|=[E:K]|J_i|\) and \([E:K]|J_0|=f_{E/K}|G_0|\)
   give the \(E\)-summand with weight \(f_{E/K}\). The remaining weights sum to
   \(f_{E/K}(\delta+1-e_{E/K})\) by `SwanInduction.level_arithmetic`, which
   uses the finite conductor induction formula for the trivial representation.

## Sources

Raynaud gives the torsion Swan induction formula over an algebraically closed
residue field in §1, Proposition 1 (c), printed p. 131. The cardinality formula
above uses fixed-element counts in a finite discrete module. Its arithmetic
terms come from Serre's Artin conductor induction formula, *Local Fields*,
VI §2, Proposition 4 and its corollary, printed pp. 101–102. Passing to the
positive lower indices removes the inertia term. [M. Raynaud, Séminaire
Bourbaki 286 (1965)](https://www.numdam.org/item/SB_1964-1966__9__129_0/).

## A different exponent uniform in the coefficient module

Module `Langlands.Correspondence.Laumon.CardinalSwanInduction`.

## The local cardinality Swan conductor

```lean
def Langlands.Henniart.Laumon.localCardinalSwan
    (K : Type uK) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (Ω : Type uΩ) [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    {Γ : Type w} [Group Γ] (M : Action AddCommGrpCat.{v} Γ) (φ : (Ω ≃ₐ[K] Ω) →* Γ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.log ((Nat.card M.V : ℝ) /
    Nat.card {m : M.V // ∀ g ∈ localAbsoluteUpperRamificationGroup K Ω t,
      (M.ρ (φ g)).asHom.hom m = m})
```

For a nonarchimedean local field `K` with separable closure `Ω`, an action `M` of a group `Γ`
on an abelian group and a homomorphism `φ : Gal(Ω/K) →* Γ`, this is
`∫_0^∞ log (|M| / |M^{φ(G^t)}|) dt`, with `G^t` the upper ramification groups of `Gal(Ω/K)`
(`Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup`). The integral is the
Bochner integral; it is meaningful when `M` is finite and fixed by an open subgroup, where the
integrand is a step function vanishing for large `t`. The upper numbering and its passage to the
absolute Galois group follow Serre, *Local Fields* (`serre-1979-local-fields`), IV §3, printed
pp. 73–75.

If `M` is a finite-dimensional vector space over a finite field `Λ` and the pulled-back Galois
action through `φ` is `Λ`-linear, each fixed group `M^{φ(G^t)}` is a `Λ`-subspace. Then
`log (|M| / |M^{φ(G^t)}|) = log |Λ| · dim_Λ (M / M^{φ(G^t)})`, so `localCardinalSwan` is
`log |Λ|` times the Swan conductor `∫_0^∞ codim M^{φ(G^t)} dt`, written with the upper
numbering. The cardinality form is defined for every finite module, of any order.

```lean
theorem Langlands.Henniart.Laumon.cardinalSwan_eq_localCardinalSwan {Γ : Type w} [Group Γ]
    (M : Action AddCommGrpCat.{v} Γ) (κ : Type u) [Field κ] [Finite κ]
    (φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →* Γ) :
    cardinalSwan M κ φ =
      localCardinalSwan (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) M φ
```

`cardinalSwan` (module `Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`),
the conductor used at the completions of a function field over a finite field `κ`, is the case
`K = κ((t))` with the valuative relation `Langlands.LocalField.Laurent.valuativeRel`; the proof is
`rfl`.

## Statement

`Langlands.Henniart.Laumon.UniformCardinalSwanInductionStatement` (universes `uK uΩ uV` of the base
field, the separable closure and the module). This module states it and does not prove it.

Data:

* `K`: a nonarchimedean local field of characteristic `p` (`[Fact p.Prime]`, `[CharP K p]`,
  `[IsNonarchimedeanLocalField K]`).
* `Ω`: a separable closure of `K` (`[IsSepClosure K Ω]`).
* `E : IntermediateField K Ω`, finite over `K`, with a local-field realization
  `S : LocalField.TopologicalData K E`. Its topology, valuative relation, valuative extension
  and local-field structure are installed with `letI`.
* `e = ClassFieldTheory.Local.localRamificationFactor K E` and
  `f = ClassFieldTheory.Local.localResidueDegree K E`, the ramification index and residue
  degree of `E/K`.

The statement asserts that some `δ : ℕ` satisfies
`differentIdeal 𝒪[K] S.Integers = maximalIdeal S.Integers ^ δ`, that is, `δ` is the exponent of
the different of `E/K`, and that for this `δ` and every action
`N : Action AddCommGrpCat.{uV} (Ω ≃ₐ[E] Ω)` with `N.V` finite and
`Action.IsDiscreteModule N` (every stabilizer open in `Gal(Ω/E)` for the Krull topology;
the predicate is that of the `WeilConjectures` package),

`localCardinalSwan K Ω (CoInd N) id = f · (localCardinalSwan E Ω N id + (δ + 1 − e) · log |N|)`

in `ℝ`. Here `CoInd N = coinducedAction (AlgEquiv.restrictScalarsHom K) N` is coinduced along
the inclusion `Gal(Ω/E) → Gal(Ω/K)` (module
`Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`), both conductors are taken
for the identity homomorphisms of `Ω ≃ₐ[K] Ω` and `Ω ≃ₐ[E] Ω`, and the conductor over `E` uses
the realization `S`; `Ω` is a separable closure of `E` by the instance
`Langlands.FieldTheory.isSepClosure_intermediateField`. Since `Gal(Ω/E)` has index `[E : K]`
in `Gal(Ω/K)`, the coinduced module is finite, of cardinality `|N|^{[E:K]}`
(`natCard_coinducedAction`, module `Langlands.Correspondence.Laumon.CardinalSwanInduction`).

The statement has the shape of `Langlands.Henniart.Laumon.LadicSwanInductionStatement`
(module `Langlands.Correspondence.Laumon.LadicSwanInduction`) with `log |N|` in place of the
dimension and finite discrete modules in place of ℓ-adic representations. No hypothesis on the
order of `N` is made: the formula holds for every finite discrete module, including those of
order divisible by `p`.

## Sources

Serre, *Local Fields* (`serre-1979-local-fields`), VI §2, Proposition 4 and its corollary,
printed pp. 101–102, give the formula for a finite Galois extension `L/K` with group
`G = Gal(L/K)`, an intermediate field `K'` fixed by `H = Gal(L/K')`, and a character `ψ` of `H`.
The Artin conductor satisfies `f(Ind ψ) = v_K(𝔡_{K'/K}) ψ(1) + f_{K'/K} f(ψ)`, with
`𝔡_{K'/K}` the discriminant of `K'/K`. With
`v_K(𝔡_{K'/K}) = f δ` this reads `a_K(Ind V) = f (a_E(V) + δ dim V)`, and removing the tame
parts `dim V − dim V^{I}` gives `sw_K(Ind V) = f (sw_E(V) + (δ + 1 − e) dim V)`, as explained
on the page `LadicSwanInduction.md`.

Serre proves the Artin induction identity by restricting the Artin character and applying
Frobenius reciprocity. The finite-module version uses the ramification-group sum of
logarithms of fixed-point indices. The fixed-point count for a coinduced module under a
normal subgroup is given by
`natCard_invariants_coinducedAction` (module
`Langlands.Correspondence.Laumon.CoinducedActionInvariants`).

Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
abéliennes*, Séminaire Bourbaki 286 (1965) (`raynaud-1965-bourbaki-286-euler-poincare`), §1,
Proposition 1 (c), printed p. 131, gives the Swan conductor of an induced module for `ℓ`-torsion
modules, `ℓ` different from the residue characteristic, with Serre's Swan module; the proof of
§4, Lemme 1, printed p. 134, uses it to compare the local terms of a finite direct image with
those above. The cardinality form stated here holds for every finite discrete module.
