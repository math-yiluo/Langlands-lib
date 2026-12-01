# A lisse sheaf tame at `0` has Swan conductor `0` at the origin

Module `Langlands.Correspondence.Laumon.TameZeroSwanProof`, namespace
`Langlands.Henniart.Laumon`.

`tameZeroSwan` has type `TameZeroSwanStatement.{u}` (module
`Langlands.Correspondence.Laumon.FourierZeroExtensionInputs`). For a finite field `k : Type u`,
a prime `ℓ` different from the characteristic of `k` and a lisse sheaf `F` on `𝔾_m = gmOpen k`
that is tame at `0` (`IsTameLisseAt k ℓ .zero F`: the wild inertia `endWildInertia k` of the
henselian end field `endField k` acts trivially on the monodromy of the pullback of `F` along
`puncturedEndToGm k .zero`), the statement says

`lissePointSwan (affineLine k) ℓ (gmOpen k) F (fourierPoint k 0) = 0`.

This is the implication (i) ⇒ (iii) of Laumon (2.1.4), p. 154 (a module on which the wild part
`P` of inertia acts trivially has Swan conductor `s(V) = 0`), for the local monodromy of `F` at
the origin, with the passage from the henselian trait to its completion.

## Statements

- `completionSwan_origin_eq_zero c F hF`: for a finite field `k`, every
  `c : PointCompletionChoice (affineLine k) (originPoint k)` and `F` tame at `0`,
  `completionSwan (gmOpen k) ℓ F c.datum = 0`.
- `tameZeroSwan : TameZeroSwanStatement.{u}`.

## Proof

`tameZeroSwan`: by `fourierPoint_zero` (module `OriginEndFieldComparison`) the rational point `0`
of `A = affineLine k` is `originPoint k`. `lissePointSwan` at a point (module `EulerPoincare`) is
`completionSwan` for a chosen `PointCompletionChoice` there, or `0` if there is none. In the
first case `completionSwan_origin_eq_zero` applies to the chosen completion choice.

`completionSwan_origin_eq_zero`: write `K = K(A)` and `D = c.datum`, with field `κ((t))` and
isomorphism `D.φ : Gal(κ((t))^sep/κ((t))) ≃ Gal(K^sep/K_Q)`. `completionSwan` is `ladicSwan`
of the local monodromy at the place `Q` of `c` along `D.φ⁻¹`.

1. By `ladicSwan_eq_zero_of_wildInertia` (module `UnramifiedCompletionSwan`) it suffices that
   every `g ∈ Gal(K^sep/K_Q)` with `D.φ⁻¹ g` in the wild inertia of `κ((t))` acts trivially on
   the local monodromy.
2. `exists_sepClosure_hom_endWildInertia c` (module `OriginCompletionComparison`) gives a ring
   map `j : K^sep → endGenericClosure k` extending `originFunctionFieldHom k : K → endField k`
   and, for `σ = D.φ⁻¹ g`, an element `ρ ∈ endWildInertia k` with `j (g x) = ρ (j x)` for all
   `x ∈ K^sep`.
3. The local monodromy at `Q` is equivalent to the restriction of the generic monodromy of `F`
   (the monodromy of the pullback along `curveGenericPoint A (gmOpen k) : Spec K → 𝔾_m`) to
   `Gal(K^sep/K_Q)` (`boundaryMonodromyRestrictionEquiv`, module `BoundaryMonodromyRestriction`;
   `FiniteRepresentation.representation_eq_one_of_equiv_restrict`). So it suffices that `g`,
   viewed in `Gal(K^sep/K)`, acts trivially on the generic monodromy.
4. Make `endField k` a `K`-algebra through `originFunctionFieldHom k`; `j` is then a
   `K`-embedding of separable closures, compatible with `g` and `ρ`. The composite
   `Spec (endField k) → Spec K → 𝔾_m` is `puncturedEndToGm k .zero`
   (`specMap_originFunctionFieldHom_comp_curveGenericPoint`). Since `F` is tame at `0`, `ρ` acts
   trivially on the monodromy of the pullback of `F` along it. `fieldMonodromy_eq_one_of_embedding`
   (module `FieldMonodromyEmbedding`) then shows that `g` acts trivially on the generic
   monodromy.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.1.4), p. 154: for an `I`-module `V`, the conditions
  "`P` acts trivially" and "`s(V) = 0`" are equivalent; (2.1.1), p. 151: the henselian trait and
  its completion `k[[π]]`.

## Axioms

`#print axioms Langlands.Henniart.Laumon.tameZeroSwan` reports `propext`, `Classical.choice` and
`Quot.sound`.
