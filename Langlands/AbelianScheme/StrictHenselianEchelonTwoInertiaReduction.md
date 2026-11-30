# Inertia of echelon two from semiabelian reduction of a Tate cover

The module `Langlands/AbelianScheme/StrictHenselianEchelonTwoInertiaReduction.lean` states
and proves `Langlands.AbelianScheme.StrictHenselianEchelonTwoInertiaReductionStatement`:
at every universe `u`,

```
StrictHenselianSemiabelianEchelonTwoStatement.{u} →
  StrictHenselianPotentialSemiabelianCoverStatement.{u} →
    StrictHenselianEchelonTwoInertiaStatement.{u}
```

That is, the Galois criterion of semistable reduction in the direction from semiabelian
reduction to inertia of echelon two (SGA 7 I, Exposé IX, Proposition 3.5, (i) ⇒ (iv), over
a strictly Henselian trait), together with the existence, for every abelian variety `A`,
of a homomorphism `J ⟶ A` surjective on rational `ℓ`-adic Tate modules from an abelian
variety `J` with semiabelian reduction after a finite separable extension, implies
Grothendieck's theorem that an open subgroup of inertia acts unipotently of echelon two on
the rational `ℓ`-adic Tate module (SGA 7 I, Exposé IX, Corollaire 3.7, over a strictly
Henselian trait). The three propositions are those of
`Langlands/AbelianScheme/StrictHenselianSemiabelianEchelonTwoStatement.lean`,
`Langlands/AbelianScheme/StrictHenselianPotentialSemiabelianCoverStatement.lean` and
`Langlands/AbelianScheme/StrictHenselianEchelonTwoInertiaStatement.lean`; their Markdown
pages give their sources.

The theorem `strictHenselianEchelonTwoInertiaReduction` proves the implication. The module
also contains two base change lemmas and a lemma of linear algebra, described below.

## Mathematical argument

Let `W` be a strictly Henselian discrete valuation ring with fraction field `L`, `A` an
abelian variety over `L`, `ℓ` a prime invertible in `W` and `s` an algebraically closed
geometric point of `Spec L`. Take `f : J → A` and the finite separable extension `L'` of
`L` given by the cover statement.

1. The geometric point `s` lifts to a geometric point `t` of `Spec L'`. Let `H` be the
   stabilizer of this lift in the fibre of the finite étale cover `Spec L' → Spec L`. It is
   an open subgroup of the fundamental group of `Spec L` at `s`, and it is the image of the
   fundamental group of `Spec L'` at `t`.
2. The integral closure `W₁` of `W` in `L'` is a strictly Henselian discrete valuation
   ring with fraction field `L'`, and `ℓ` is invertible in `W₁`. By the cover statement,
   the base change `J_{L'}` has a Néron model over `W₁` with semiabelian geometric
   reduction, so by the criterion (i) ⇒ (iv) the fundamental group of `Spec L'` at `t`
   acts on `V_ℓ(J_{L'})` with `(σ - 1)(τ - 1) = 0`.
3. The Tate module of `J_{L'}` at `t` is the Tate module of `J` at `s`, compatibly with the
   actions through the map of fundamental groups. So `(g - 1)(h - 1) = 0` on `V_ℓ(J)` for
   all `g` and `h` in `H`.
4. `V_ℓ(J) → V_ℓ(A)` is surjective and equivariant, so the identity passes to `V_ℓ(A)`.

This is the route of SGA 7 through semiabelian reduction, read backwards: SGA 7 IX deduces
the semistable reduction theorem 3.6 from Corollaire 3.7 and the criterion 3.5, and proves
3.7 through étale cohomology. Here 3.7 is deduced from the criterion 3.5 and the
semistable reduction of the covering abelian variety `J`.

## Lean proof

The lemmas of the module are the following.

- `Tate.PrimeAdic.integralBaseChange_monodromy` and
  `Tate.PrimeAdic.rationalBaseChange_monodromy`, in the namespace
  `Langlands.AbelianScheme.Tate.PrimeAdic`: for a morphism `b : S' ⟶ S`, a geometric point
  `t` of `S'` and an abelian scheme `A` over `S`, the prime-adic comparisons
  `Tate.PrimeAdic.integralBaseChange b A (Over.mk t) p` and
  `Tate.PrimeAdic.rationalBaseChange b A (Over.mk t) p` (from
  `Langlands/AbelianScheme/Tate/PrimeBaseChange.lean`) send the monodromy of `σ` on the
  base change at `t` to the monodromy of `fundamentalGroupMap b t (t ≫ b) rfl ht hs σ` on
  `A` at `t ≫ b`. The integral statement is checked at every level `p ^ n` by
  `Tate.levelBaseChange_monodromy` (from
  `Langlands/AbelianScheme/Tate/PointedMonodromyBaseChangeProof.lean`); the rational one
  follows on pure tensors.
- `sub_one_mul_sub_one_eq_zero_of_surjective`, in the namespace
  `Langlands.AbelianScheme`: if a surjective linear map `q : M → N` satisfies
  `a' (q x) = q (a x)` and `b' (q x) = q (b x)`, then `(a - 1) * (b - 1) = 0` implies
  `(a' - 1) * (b' - 1) = 0`.

The proof of `strictHenselianEchelonTwoInertiaReduction` follows the argument above.

- From the cover statement it obtains `J`, `f`, the surjectivity `hsurj` of
  `Tate.PrimeAdic.rationalMap (Over.mk s) ℓ f`, the field `L'` with
  `Module.Finite L L'` and `Algebra.IsSeparable L L'`, and the Néron models over every
  admissible `W'`.
- Writing `b = Spec.algebraMap L L'`, the point `fieldExtensionCoverPoint L L' s` of the
  cover `fieldExtensionCover L L'` gives `t` with `t ≫ b = s`, and `s` is replaced by
  `t ≫ b`. The open subgroup is the stabilizer of the point `Over.homMk t rfl` of the
  fibre, open by Mathlib's `stabilizer_isOpen` for the continuous action on the discrete
  fibre.
- `W₁ = integralClosure W L'` receives its instances as in
  `Langlands/AbelianScheme/AbelianInertiaSplitReduction.lean`:
  `IsDiscreteValuationRing.isDiscreteValuationRing_integralClosure`,
  `IsDiscreteValuationRing.henselianLocalRing_integralClosure` and
  `IsDiscreteValuationRing.isLocalHom_algebraMap_integralClosure` from the
  `WeilConjectures` package,
  `Stacks.DiscreteValuationRing.Ramification.isFractionRing_integralClosure`, and the
  separable closedness of the residue field of `W₁`, algebraic over that of `W`. The
  cover statement at `W' = W₁` gives the Néron model `N` of the base change of `J`.
- For `g` and `h` in the stabilizer, `exists_fundamentalGroupMap_eq_iff` (from
  `Langlands/AlgebraicGeometry/FiniteEtale/CoverStabilizerLift.lean`) gives `σ` and `τ` in
  the fundamental group of `Spec L'` at `t` mapping to them. The semiabelian criterion,
  applied to `W₁`, `L'`, the base change of `J`, `N`, `t`, `σ` and `τ`, gives the identity
  on the rational Tate module of the base change; the invertibility of the powers of `ℓ`
  on `Spec L'` comes from `Tate.isUnit_natCast_pullback`.
- `sub_one_mul_sub_one_eq_zero_of_surjective` with `q` the linear equivalence
  `Tate.PrimeAdic.rationalBaseChange b J (Over.mk t) ℓ` and the intertwining
  `Tate.PrimeAdic.rationalBaseChange_monodromy` gives the identity for `g` and `h` on the
  rational Tate module of `J` at `t ≫ b`.
- `sub_one_mul_sub_one_eq_zero_of_surjective` with `q = Tate.PrimeAdic.rationalMap` of `f`,
  surjective by `hsurj`, and the intertwining `Tate.PrimeAdic.rationalMonodromy_map` gives
  the identity on the rational Tate module of `A`.
