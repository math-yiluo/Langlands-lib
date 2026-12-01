# Rationality of divisible torsion under unipotent monodromy

`Langlands.AbelianScheme.UnipotentMonodromyDivisibleTorsionStatement` says
that if the Galois group of a field `L` acts unipotently on the rational
`ℓ`-adic Tate module of an abelian variety `A` over `L`, then a sequence of
points of `A` of `ℓ`-power order rational over a finite separable extension
`L'` of `L`, each a multiple by `ℓ` of the next, consists of `L`-rational
points. The module states the proposition and does not prove it.

## Statement

For every universe `u`, let `L` be a field, `A` an abelian scheme over
`Spec L` (an abelian variety over `L`), and `ℓ` a natural number with
`Fact ℓ.Prime` and `IsUnit (ℓ : L)`. Suppose that for every algebraically
closed field `Ω` in universe `u`, every geometric point
`s : Spec Ω ⟶ Spec L`, every family `hu` of invertibility witnesses for the
powers of `ℓ` in `Γ(Spec L, ⊤)`, and every `g` in
`FundamentalGroup s (geometricFiberFinite s)`, the endomorphism
`(ρ g).toLinearMap - 1` of the rational `ℓ`-adic Tate module of `A` is
nilpotent, where `ρ` is
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu` (from
`Langlands/AbelianScheme/Tate/PrimeMonodromy.lean`). This is word for word
the hypothesis on `A` in `StrictHenselianIsogenyFactorFiniteKernelStatement`.

Let `L'` be a field with an `L`-algebra structure that is finite
(`Module.Finite L L'`) and separable (`Algebra.IsSeparable L L'`). An
`L'`-valued point of `A` is a morphism
`Over.mk (Spec.algebraMap L L') ⟶ A.toGrp.X` in the category of schemes over
`Spec L`, that is, a morphism `Spec L' ⟶ A` over `Spec L`; an `L`-valued
point is a morphism `Over.mk (𝟙 (Spec L)) ⟶ A.toGrp.X`, a section of `A`.
Both sets of points are groups under the group law of `A` (the monoid
structure on morphisms into a group object, written multiplicatively;
`open scoped CategoryTheory.MonObj`).

Let `a : ℕ → (Over.mk (Spec.algebraMap L L') ⟶ A.toGrp.X)` and `ν : ℕ` be
such that `a 0 ^ (ℓ ^ ν) = 1` and `a (r + 1) ^ ℓ = a r` for every `r`. Then
for every `r` there is an `L`-valued point `b` with
`Over.homMk (Spec.algebraMap L L') _ ≫ b = a r`: the point `a r` is the
restriction of `b` along `Spec L' ⟶ Spec L`.

## Why it holds

The module contains no proof; the following argument shows why the
statement holds. Since `ℓ` is invertible in `L`, the `ℓ`-power torsion of `A`
is rational over a separable closure `L^s` of `L` containing `L'`, and the
Galois group `Γ = Gal(L^s/L)` acts on it. The finite étale fundamental
group `FundamentalGroup s (geometricFiberFinite s)` at a geometric point
over `L^s` plays the role of `Γ`: it acts on the geometric points of the
finite étale `L`-schemes `A[ℓ^m]` as `Γ` acts on their `L^s`-points. Put `t_{ν+r} = a r`, a point of `A[ℓ^{ν+r}]`,
and `t_s = ℓ^{ν-s} a 0` for `s < ν`. Then `ℓ t_{s+1} = t_s` for all `s`, so
`t = (t_s)` is an element of the integral Tate module `T_ℓ(A)`. It is fixed
by the open subgroup `Γ' = Gal(L^s/L')` of `Γ`.

Let `g ∈ Γ`. As `Γ'` has finite index, two of the cosets `g^a Γ'` coincide,
so `g^m ∈ Γ'` for some `m > 0`. As `N = ρ g - 1` is nilpotent on `V_ℓ(A)` and
`m` is invertible in `ℚ_ℓ`, `(ρ g)^m - 1 = N u` with
`u = 1 + ρ g + … + (ρ g)^{m-1} = m + (nilpotent)` invertible, so `ρ g` fixes
the image of `t` in `V_ℓ(A)`. The map `T_ℓ(A) → V_ℓ(A)` is injective and
equivariant, so `g` fixes `t` and each of its coordinates `t_s`. Hence every
`a r` is a point of `A(L^s)` fixed by `Γ`, that is, a point of `A(L)`.

## Sources

The statement is a derived one: it is the rationality part of step 3 of the
argument on the page of `StrictHenselianIsogenyFactorFiniteKernelStatement`
(`Langlands/AbelianScheme/StrictHenselianIsogenyFactorFiniteKernelStatement.md`),
which descends the action of inertia in the Galois criterion of semistable
reduction (A. Grothendieck, SGA 7 I, Exposé IX, Corollaire 3.8,
(vi) ⇒ (i)) by the methods of Bosch, Lütkebohmert and Raynaud,
*Néron Models*, §7.3 and §7.4. The invertibility of
`u = ∑_{i<m} (ρ g)^i` is the Library lemma
`isUnit_geom_sum_of_isNilpotent_sub_one`
(`Langlands/AbelianScheme/StrictHenselianUnipotentInertiaSemiabelianReduction.lean`).
