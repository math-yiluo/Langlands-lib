# Proof: the centralizer of a maximal torus of the fixed group is a maximal torus

The theorem `Langlands.Endoscopy.Weighted.fixedTorusCentralizer.{u}` proves the Library
proposition `Langlands.Endoscopy.Weighted.FixedTorusCentralizerStatement.{u}`, imported from
[`FixedTorusCentralizer`](FixedTorusCentralizer.md), in every universe `u`. The statement is
unchanged and there are no additional hypotheses.

```lean
theorem fixedTorusCentralizer : FixedTorusCentralizerStatement.{u}
```

The proposition: let `K` be a field of characteristic zero, `G` a connected reductive group
over `K`, `α : Aut G` with `α ^ m = 1` for some `m > 0`, `i : D ⟶ G` the neutral component of
the fixed points of `α` (`IsConnectedFixed α i`), and `s : S.toGrp ⟶ D` a maximal torus of
`D`. Then the centralizer of `S` in `G` is represented by a maximal torus of `G`. This is
Steinberg's theorem as stated in Kottwitz–Shelstad, *Foundations of twisted endoscopy*,
Theorem 1.1.A(4). The Lean proof does not use the `α`-stable Borel pairs of that source. It
argues with Lie algebras and Kreknin's theorem on automorphisms of finite order.

## Outline

Let `H` be the centralizer of `S` in `G`. It is connected reductive, and `α` restricts to an
automorphism `a` of `H` with `a ^ m = 1`. A tangent vector of `H` fixed by `a` is tangent to
the fixed group, and hence to `D`. It centralizes `S` in `D`, so it is tangent to `S`, which is
central in `H`. So the differential `σ` of `a` is an automorphism of finite order of the
reductive Lie algebra of `H` all of whose fixed vectors are central. By Kreknin's theorem
the Lie algebra of `H` is abelian, so `H` is a torus. A torus that is the centralizer of a
torus is a maximal torus.

## Auxiliary results (namespace `FixedTorusCentralizer`)

- `exists_lieKernel_lift_of_isOpenImmersion`: along an open immersion of group schemes
  `j : D ⟶ C`, every tangent vector of `C` comes from a tangent vector of `D`. This applies
  `Lie.exists_dualNumberLift_of_openImmersion` (module `Dynamic.NormalSubgroupProduct`) to
  the dual-number point, whose reduction is the identity.
- `lie_eq_zero_of_isCentral`: let `z : Z ⟶ H` be central (`IsCentral z`) and let `X` be a
  tangent vector of `H` that factors through `Z`. Then `⁅X, Y⁆ = 0` for every tangent
  vector `Y`. Since `z` is central, `Y` lies in the tangent space
  `Lie.elementCentralizerLie H X` of the adjoint centralizer of `X`. By
  `Lie.mem_elementCentralizerLie_iff_adjointDifferential_self` and
  `Lie.adjointDifferentialLieHom_apply_bracket`, this says exactly that `⁅X, Y⁆ = 0`.
- `isConnectedReductive_of_isConnectedFixed`: `D` is connected reductive. The automorphism
  `α` gives an action `θ` of the cyclic group `Θ = ULift (Multiplicative (ZMod m))`, of order
  `m`, which is invertible in `K`. The fixed points of `α` are the fixed points of `θ`
  (`Geometry.Building.isFixedPointRepresentation_iff_endomorphismFixed`). The theorem
  `Geometry.Building.finiteFixedReductive` makes their representing group `C` smooth, with
  connected reductive identity component. `D` is open in `C` and connected, so it is
  isomorphic to the identity component (`exists_iso_of_isOpenImmersion_of_connected`).
- `lie_eq_zero_of_fixed`: let `c : H ⟶ G` represent the centralizer of `s ≫ i`, and let
  `a : H ⟶ H` satisfy `a ≫ c = c ≫ α`. A tangent vector `X` of `H` fixed by `a` brackets to
  zero with every tangent vector. The proof:
  1. `c ∘ X` is a dual-number point of `G` fixed by `α`, so it factors through the fixed
     group `C`, as a tangent vector of `C`.
  2. It lifts along the open immersion `D ⟶ C` to a tangent vector `z` of `D`
     (`exists_lieKernel_lift_of_isOpenImmersion`).
  3. Since `c ∘ X` centralizes `s ≫ i` and `i` is a monomorphism, `z` centralizes `s` in `D`.
  4. `D` is connected reductive (`isConnectedReductive_of_isConnectedFixed`), so the
     centralizer of its maximal torus `s` is `s` itself (`maximalTorusCentralizer`, module
     `Absolute.MaximalTorusCentralizerProof`). Hence `z` factors through `S`.
  5. The factorization `s'` of `s ≫ i` through `H` is central
     (`BruhatTits.Cartan.isCentral_of_torusCentralizer`). Now `X` factors through `s'`, and
     `lie_eq_zero_of_isCentral` applies.
- `isMaximalTorus_of_torusCentralizer`: let a closed subgroup `c : T ⟶ G`, with `T` a torus,
  represent the centralizer of some `t : S ⟶ G`. Then `c` is a maximal torus. A torus `T'`
  containing `T` is commutative and contains the image of `t`, so it centralizes `t` and
  factors through `c`. The two factorizations are mutually inverse.

## The main proof

1. **The centralizer.** `relativeTorusCentralizer_hasSmoothClosedRepresentative` (module
   `Torus.RelativeCentralizerDescent`) gives a smooth closed subgroup `c : H ⟶ G`
   representing the centralizer of the torus `s ≫ i`. `H` is connected
   (`IsTorus.connectedSpace_centralizer`, module `Torus.CentralizerConnected`). Its identity
   component is connected reductive (`multiplicativeTypeCentralizerReductive`), and
   `IdentityComponent.connectedIso` transports this to `H`.
2. **The restriction of `α`.** Every point of `D` is fixed by `α`. So `α` maps the
   centralizer of `s ≫ i` into itself, and the representation gives `a : H ⟶ H` with
   `a ≫ c = c ≫ α` (`IsRepresentedBy.liftOfLE`).
3. **The differential.** `σ = Lie.targetMapLieHom a K` is a Lie algebra endomorphism of
   `Additive (lieKernel H K)`. Since `c` is a monomorphism and `α ^ m = 1`, we get
   `σ ^ m = 1`, by induction on the power.
4. **The Lie algebra is abelian.** The fixed vectors of `σ` are central
   (`lie_eq_zero_of_fixed`). The Lie algebra of the connected reductive group `H` has central
   radical (`Lie.hasCentralRadical_of_isConnectedReductive`). So it is abelian by
   `Algebra.Kreknin.isLieAbelian_of_pow_eq_one` (module
   [`Algebra.KrekninCharZero`](../../Algebra/KrekninCharZero.md)).
5. **`H` is a maximal torus.** `IsConnectedReductive.isTorus_of_lie_eq_zero` (module
   [`GroupScheme.Lie.AbelianLieReductiveTorus`](../../GroupScheme/Lie/AbelianLieReductiveTorus.md))
   makes `H` a torus. As a commutative group scheme `T` (with `hT.isCommMonObj`), it
   represents the centralizer of `s ≫ i`, and `isMaximalTorus_of_torusCentralizer` makes it a
   maximal torus.
