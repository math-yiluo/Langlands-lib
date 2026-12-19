# Closedness of twisted orbits of the identity in a connected solvable group

Module `Langlands.Endoscopy.SimultaneousTransfer.TwistedClassBorelOrbit`, namespace
`Langlands.Endoscopy.SimultaneousTransfer.TwistedClassClosed`.

`k` is a field, algebraically closed in the main theorem. Rational points are morphisms
`Over.mk (𝟙 (Spec k)) ⟶ X`, identified with their image `x.left pt` of the closed point of
`Spec k`, as in `Langlands.Endoscopy.SimultaneousTransfer.TwistedClassSaturation`.

## Twisted action of a subgroup

For a homomorphism `u : U ⟶ B` and an endomorphism `e : B ⟶ B` of group schemes:

- `twistedSubgroupAction u e : U × B ⟶ B` is `(n, x) ↦ u(n) x e(u(n))⁻¹`.
  `lift_twistedSubgroupAction` evaluates it on points.
- `twistedSubgroupSchemeAction u e` is the scheme action of `U` on `B` defined by this morphism.
  It is built with `schemeActionOfPointLaws`, which checks the unit and associativity laws on
  points.
- `comp_twistedSubgroupSchemeAction_orbit`: the orbit map of the identity sends `n` to
  `u(n) e(u(n))⁻¹`.

## `exists_isClosed_twistedOrbit_of_solvable`

Let `B` be a smooth, connected, affine, solvable group scheme over an algebraically closed field
`k`. Let `f : T ⟶ B` be a maximal torus, `e` an automorphism of `B`, and `d` an endomorphism of
`T` with `f ∘ d = e ∘ f`. Then there is a closed subset `Y ⊆ B` whose rational points are exactly
the elements `b e(b)⁻¹` with `b ∈ B(k)`.

The proof combines the Kostant–Rosenlicht theorem for the unipotent part of `B` with the image of
the torus homomorphism `t ↦ t d(t)⁻¹`. It follows these steps.

1. **Semidirect decomposition.** By `solvableMaximalTorusSemidirect` (Milne, *Algebraic Groups*,
   2017, 16.33(d)), `B` has a closed, smooth, connected, unipotent, normal subgroup `u : U ⟶ B`.
   This subgroup contains every closed unipotent subgroup of `B`. Multiplication
   `U × T ⟶ B`, `(n, t) ↦ u(n) f(t)`, is an isomorphism. Maximality applied to `u ∘ e` shows that
   `e` maps `U(k)` into `U(k)`. Normality shows that conjugation by `B(k)` preserves `U(k)`.

2. **Orbit of the unipotent part.** `U` acts on the affine scheme `B` by
   `twistedSubgroupSchemeAction u e`. By the Kostant–Rosenlicht theorem
   `unipotentAffineOrbitClosed` (Milne, 2017, Theorem 17.64), the orbit `V` of the identity is
   closed. Its rational points are the elements `u(n) e(u(n))⁻¹`.

3. **Image of the torus map.** `ψ = 𝟙 / d : T ⟶ T` is the homomorphism `t ↦ t d(t)⁻¹`. By
   `affineHomImage`, `ψ = iψ ∘ qψ` with `iψ : I ⟶ T` a closed immersion and `qψ` flat, surjective
   and locally of finite presentation.

4. **A closed set upstairs.** Let `α : U × T ⟶ B` be `(m, t) ↦ f(t)⁻¹ u(m) f(t)`, and let
   `A = α⁻¹(V)`, a closed subset of `U × T`. The map `Φ = id × qψ : U × T ⟶ U × I` is flat and
   locally of finite presentation, hence open, and it is surjective.

5. **Saturation.** `A` is saturated along `Φ` on rational points. Suppose `Φ(m, t) = Φ(m', t')`.
   Then `m = m'` and `ψ(t) = ψ(t')`, so `s = t⁻¹ t'` satisfies `d(s) = s`, hence
   `e(f(s)) = f(s)`. If `f(t)⁻¹ u(m) f(t) = u(n) e(u(n))⁻¹`, choose `n₂` with
   `u(n₂) = f(s)⁻¹ u(n) f(s)`. Then `f(t')⁻¹ u(m) f(t') = u(n₂) e(u(n₂))⁻¹`. By
   `isClosed_image_of_saturated`, `Φ(A)` is closed.

6. **The set `Y`.** Let `J = id × iψ : U × I ⟶ U × T`, a closed immersion, and let
   `Y = μ(J(Φ(A)))`, where `μ` is the multiplication isomorphism of step 1. `Y` is closed.

7. **Rational points of `Y`.** By `exists_rationalPoint_of_mem_image`, the rational points of
   `Y` are the products `u(m) f(ψ(t)) = u(m) f(t) e(f(t))⁻¹` with `(m, t) ∈ A` rational. The
   condition `(m, t) ∈ A` means `u(m) = f(t) u(n) e(u(n))⁻¹ f(t)⁻¹` for some `n`. Then
   `u(m) f(t) e(f(t))⁻¹ = b e(b)⁻¹` with `b = f(t) u(n)`.

   Conversely, write `b = f(t) u(n)` by step 1. Choose `n'` with `u(n') = e(u(n))`, and `m` with
   `u(m) = f(t) u(n n'⁻¹) f(t)⁻¹`. Then `(m, t) ∈ A`, and `(m, t)` maps to `b e(b)⁻¹`.
