# Two properties of the sheaves attached to representations by a Galois cover

`Langlands/Correspondence/Laumon/TorsionCyclicGaloisCoverSteps.lean`, namespace
`Langlands.Henniart.Laumon`.

This module states two propositions as Prop-valued definitions and proves neither. Both concern
the sheaves attached to representations by a finite étale Galois cover. They are the geometric
inputs of the argument for cyclic groups sketched under *Use* below, which is one route to the
finite-coefficient Euler characteristic formula for sheaves trivialized by a Galois cover of
order prime to `ℓ` (M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie
des variétés abéliennes*, Séminaire Bourbaki 286, 1965, §4, Lemme 2, pp. 134–137;
`TorsionPrimeToCharGaloisCoverStatement` in
[`TorsionEulerPoincareFormulaSteps`](TorsionEulerPoincareFormulaSteps.md)). Their provenance is
*derived*; Raynaud states neither of them.

- The first, invariance of `χ_c` under twisting by an automorphism of a cyclic group, is derived
  from Weil's formula for the characters of a group of automorphisms of a curve. This is the
  character identity that Raynaud reduces modulo `ℓ` in his proof of Lemme 2 (formula (4),
  p. 136). Here it is adapted to the compactly supported cohomology of the open cover.
- The second is the description of the stalks of an attached sheaf by evaluation at a point of a
  torsor fibre. It underlies Raynaud's computation in the proof of Lemme 2, where the sheaf
  attached to the cover is given by the function module `Hom(G, M')` and its local terms are
  computed on the stabilizer `G_{x'}` of a point `x'` (pp. 134–135).

## Notation

- A *Galois cover* of a scheme `V` with finite group `Q` is a `Scheme.GaloisCover (ULift Q) V`
  (weil-conjectures): a finite étale surjective `V`-scheme `c.P` with a simply transitive left
  action of `Q` over `V`. For a commutative ring `Λ`, `c.associatedModuleFunctorOver Λ` sends a
  representation `N` of `Q` over `Λ` to the sheaf `F_N` of `Q`-equivariant locally constant
  sections of `c.P` with values in `N`; `F_N` is the sheaf *attached* to `N`.
- `torsionCompactEulerCharacteristic Λ (openOver X U).hom F` is `χ_c(U_k̄, F)`, the alternating
  sum of the dimensions over `Λ` of the compactly supported cohomology of `F` over the geometric
  fibre ([`EulerPoincare`](EulerPoincare.md)).
- `torsionBoundaryModule Λ F 𝔮` is the local Galois module of `F` at `𝔮`
  ([`EulerPoincare`](EulerPoincare.md)): the fibre of `F` at the geometric point
  `Spec K(C)^sep → Spec K_𝔮 → U`, as an abelian group, with its action of
  `Gal(K(C)^sep / K_𝔮)`, where `K_𝔮 = placeDecompositionField C W 𝔮` is the fixed field of the
  stabilizer of `𝔮` in `Gal(K(C)^sep / K(C))`. When `C` is a smooth integral curve over a field,
  `W` an affine open and `𝔮` a maximal ideal above a closed point of `W`, `𝔮` defines a place of
  `K(C)^sep` and `K_𝔮` is its decomposition field. For an arbitrary integral scheme a maximal
  ideal `𝔮` need not define a valuation, but `K_𝔮` is still defined.
- `Rep.res α M`, for a group automorphism `α` of `Q`, is the representation `M` with `g` acting
  as `α(g)`: the twist of `M` by `α`.

## `CyclicGaloisCoverCompactEulerTwistStatement`

Let `X` be a proper smooth integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ`
a finite field with `ringChar Λ ≠ ringChar k`, `Q` a finite cyclic group whose order is not
divisible by `ringChar Λ`, and `c` a Galois cover of `U` with group `Q` and connected total
space. For every automorphism `α` of `Q` and every finite-dimensional representation `M` of `Q`
over `Λ`,

`χ_c(U_k̄, F_{Rep.res α M}) = χ_c(U_k̄, F_M)`.

```lean
def CyclicGaloisCoverCompactEulerTwistStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ] [Finite Λ],
    ringChar Λ ≠ ringChar k →
    ∀ (Q : Type u) [Group Q] [Finite Q] [IsCyclic Q] (c : Scheme.GaloisCover (ULift.{u + 1} Q) U)
      [ConnectedSpace c.P], ¬ ringChar Λ ∣ Nat.card Q →
    ∀ (α : Q ≃* Q) (M : Rep.{u + 1} Λ Q), FiniteDimensional Λ M.V →
      torsionCompactEulerCharacteristic Λ (openOver X U).hom
          ((c.associatedModuleFunctorOver Λ).obj (Rep.res α.toMonoidHom M)) =
        torsionCompactEulerCharacteristic Λ (openOver X U).hom
          ((c.associatedModuleFunctorOver Λ).obj M)
```

**Origin.** Let `P` be the total space of `c`. Since `|Q|` is prime to `ℓ`, taking
`Q`-invariants is exact, and `χ_c(U_k̄, F_M)` is the dimension of the `Q`-invariants of the
virtual representation `H_c^*(P_k̄, Λ) ⊗ M` (up to the convention of duals). By Brauer character
theory it equals `|Q|⁻¹ Σ_g L(g) · β_M(g⁻¹)`, where `β_M` is the Brauer character of `M` and
`L(g)` is the alternating trace of `g` on the `ℓ`-adic cohomology `H_c^*(P_k̄, ℚ_ℓ)`.

The numbers `L(g)` are rational integers. Serre's formula applies to a connected curve, and
`P_k̄` may be disconnected even though `P` is connected. For example, the constant quadratic
cover of the projective line over `k` is connected, but over `k̄` it is two projective lines,
which the nonidentity element exchanges. So the trace is computed component by component:

- `Q` permutes the connected components `P_1, …, P_r` of `P_k̄`. As `H_c^*(P_k̄, ℚ_ℓ)` is the
  direct sum of the `H_c^*(P_i, ℚ_ℓ)` and `g` maps the summand of `P_i` to that of `g(P_i)`,
  only the components stabilized by `g` contribute to `L(g)`.
- Let `P_i` be stabilized by `g`, with stabilizer `Q_i`. Then `Q_i` acts freely on the smooth
  connected curve `P_i`, and the action extends to its smooth compactification `P̄_i`, a
  connected projective nonsingular curve over `k̄`. When `P_i` is proper (for instance when
  `U = X`, as in the example above), `P̄_i = P_i` and the boundary `P̄_i ∖ P_i` is empty.
- Weil's formula for the characters of `Q_i` on `H^*(P̄_i, ℚ_ℓ)` (J.-P. Serre, *Local Fields*,
  Ch. VI, §4, Proposition 7, p. 106: the alternating character is
  `E(P̄_i / Q_i) · r_{Q_i} − Σ_P a_P`) shows that the alternating trace of `g` on
  `H^*(P̄_i, ℚ_ℓ)` is a rational integer. For `g ≠ 1` this is a special case of the Lefschetz
  formula proved by Weil; for `g = 1` it is the Hurwitz formula.
- The alternating trace of `g` on `H_c^*(P_i, ℚ_ℓ)` is that integer minus the number of points of
  the finite set `P̄_i ∖ P_i` fixed by `g` (the trace of `g` on the permutation module of the
  boundary points, zero when the boundary is empty).

Raynaud reduces Weil's character identity modulo `ℓ` in his proof of Lemme 2 (Raynaud 1965, §4,
formula (4), p. 136), on the complete curve. The twist invariance is derived from it here, for
compact supports.

An automorphism `α` of the cyclic group `Q` is a power map `g ↦ g^t` with `t` prime to `|Q|`.
The values of a character satisfy `L(g^t) = σ_t(L(g))` for the automorphism `σ_t : ζ ↦ ζ^t` of
the cyclotomic field; as `L(g)` is rational, `L(g^t) = L(g)`. Substituting `h = α(g)` in the
sum shows that the pairing for `Rep.res α M` equals the pairing for `M`.

The statement assumes that `c.P` is connected; the argument above does not use this.

## `GaloisCoverBoundaryModuleStatement`

Let `C` be an integral scheme, `U` and `W` nonempty opens of `C`, `𝔮` an ideal of the integral
closure of `Γ(C, W)` in `K(C)^sep`, `K_𝔮` the fixed field of its stabilizer, `Q` a finite group
and `c` a Galois cover of `U` with group `Q`. There is a group homomorphism
`ψ : Gal(K(C)^sep / K_𝔮) →* Q` such that, for every field `Λ` and every representation `N` of `Q`
over `Λ`, there is an isomorphism of abelian groups

`e : torsionBoundaryModule Λ F_N 𝔮 ≅ N` with `e(σ · m) = N.ρ(ψ(σ))(e(m))`

for all `σ ∈ Gal(K(C)^sep / K_𝔮)` and all `m`. The homomorphism `ψ` depends only on `c` and `𝔮`,
not on `Λ` or `N`.

```lean
def GaloisCoverBoundaryModuleStatement : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U] (W : C.Opens) [Nonempty W]
    (𝔮 : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (Q : Type u) [Group Q] [Finite Q] (c : Scheme.GaloisCover (ULift.{u + 1} Q) U),
    ∃ ψ : Gal(SeparableClosure C.functionField/placeDecompositionField C W 𝔮) →* Q,
      ∀ (Λ : Type (u + 1)) [Field Λ] (N : Rep.{u + 1} Λ Q),
        ∃ e : (torsionBoundaryModule Λ ((c.associatedModuleFunctorOver Λ).obj N) 𝔮).V ≃+ N.V,
          ∀ σ m, e (((torsionBoundaryModule Λ ((c.associatedModuleFunctorOver Λ).obj N)
            𝔮).ρ σ).asHom.hom m) = N.ρ (ψ σ) (e m)
```

**Origin.** The local Galois module of `F_N` is its fibre at the geometric point
`t : Spec K(C)^sep → U`. The fibre of `c.P` over `t` is a `Q`-torsor. A point `x` of it
identifies the fibre of `F_N`, the `Q`-equivariant maps from the fibre of `c.P` to `N`, with `N`
by evaluation at `x`. An element `σ` of the Galois group moves `x` to `g_σ · x` for a unique
`g_σ ∈ Q`. Since the actions of `Q` and of the Galois group on the fibre commute,
`g_{στ} = g_τ g_σ`, so `σ ↦ g_σ⁻¹` is a homomorphism. When `σ` acts on equivariant maps by
precomposition with `σ⁻¹`, evaluation at `x` intertwines `σ` with `N.ρ(g_σ⁻¹)`, so one can take
`ψ(σ) = g_σ⁻¹`. This does not depend on `N` or `Λ`. The same construction on all of
`Gal(K(C)^sep / K(C))` gives the homomorphism attached to the generic fibre of `c` (the pullback
of `c.P` to `Spec K(C)`) and the chosen point `x` of its geometric fibre; `ψ` is its restriction to
`Gal(K(C)^sep / K_𝔮)`. Over an arbitrary integral base this generic homomorphism need not
determine the cover, and the proposition does not claim that it does.

This description of the stalks by evaluation at a point of a torsor fibre underlies Raynaud's
computation in the proof of Lemme 2 (Raynaud 1965, §4, pp. 134–135). There the sheaf attached to
the cover is given by the function module `Hom(G, M')`, and its local terms at a closed point `x`
are computed on the stabilizer `G_{x'}` of a point `x'` above `x`.

## Use

For a cyclic group `Q` of order prime to `ℓ`, the defect
`χ_c(U_k̄, F_M) − dim(M) · χ_c(U_k̄, Λ) + Σ_{z ∉ U} deg(z) · sw_z(F_M)` of the Euler characteristic
formula is an additive function of `M`. The first proposition makes its first term invariant
under twisting `M` by automorphisms of `Q`; the second identifies the local Galois modules of
`F_M` with `M` through a homomorphism `ψ` independent of `M`, which makes the Swan terms invariant
under such twists as well (an automorphism of a cyclic group maps each subgroup to itself, so the
invariants of the ramification groups have the same dimension) and makes them vanish when `Q`
acts trivially on `M`. Together with the vanishing of the defect for the permutation
representations `Λ[Q ⧸ K]`, which are attached to constant sheaves on intermediate covers, the
algebraic fact that an additive function on the representations of a finite cyclic group which
is invariant under its automorphisms and vanishes on these permutation representations vanishes
on every finite-dimensional representation (`Langlands.FiniteRep.CyclicTwistInvariantVanishingStatement`)
then shows that the defect vanishes for every finite-dimensional `M`.

## Sources

- M. Raynaud, *Caractéristique d'Euler-Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286, 1965 (`raynaud-1965-bourbaki-286-euler-poincare`), §4,
  Lemme 2 and its proof, pp. 134–137.
- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer, 1979
  (`serre-1979-local-fields`), Ch. VI, §4, Proposition 7 and the remark after it, p. 106.
