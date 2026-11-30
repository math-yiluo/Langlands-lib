# Surjectivity of the `ℓ`-adic Tate module map of a Chevalley quotient: proof

The module `Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveProof` proves the
proposition `Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveStatement` (module
`Langlands.AbelianScheme.ChevalleyQuotientTateSurjectiveStatement`, imported unchanged). The
exact-target theorem is `Langlands.AbelianScheme.chevalleyQuotientTateSurjective`.

## Statement proved

Let `k` be an algebraically closed field, `ℓ` a prime with `(ℓ : k) ≠ 0`, `G` a commutative group
scheme over `Spec k`, `B` an abelian scheme over `Spec k`, and `q : G ⟶ B.toCommGroupScheme` a
homomorphism whose underlying morphism of schemes is smooth and surjective and whose
scheme-theoretic kernel `CommGroupScheme.kernel q` is smooth, affine and connected. Then the
map of integral `ℓ`-adic Tate modules
`GroupScheme.Tate.PrimeAdic.map (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q)`, formed from
`k`-points, is surjective. The proof does not use that the kernel is affine.

## Proof

The proof separates a statement about point groups from the two geometric inputs.

### Point groups

`Langlands.GroupScheme.Tate.PrimeAdic.map_surjective_of_points` is stated for any scheme `S`,
commutative group objects `G` and `H` of `Over S`, a homomorphism `f : G ⟶ H`, a test object `T`
and a prime `p`. Assume

- (lifting) every point `b : T ⟶ H.X` is `g ≫ f` for some point `g : T ⟶ G.X`;
- (divisibility in the kernel) every point `x : T ⟶ G.X` with `x ≫ f = 1` is `y ^ p` for some
  point `y` with `y ≫ f = 1`.

Then the map `Tate.PrimeAdic.map T p f` of integral `p`-adic Tate modules is surjective.
Write the point groups additively. The proof uses one lifting step,
`exists_level_lift_succ`: let `x` be a point killed by `p ^ n` and `b` a point killed by
`p ^ (n + 1)` with `f(x) = p · b`. Then some point `y` killed by `p ^ (n + 1)` has `f(y) = b`
and `p · y = x`. To find it, choose `g` with `f(g) = b`. The point `p · g - x` lies in the
kernel of `f`, so it equals `p · w` for some `w` in the kernel. Put `y = g - w`. Then
`f(y) = b`, `p · y = x`, and `p ^ (n + 1) · y = p ^ n · x = 0`. The transition maps of the
Tate module are multiplication by `p` on sections (`toSection_transition_succ`).

Given `b = (b_n)` in the Tate module of `H`, a sequence of torsion points `x_n` with
`f(x_n) = b_n` and `p · x_{n+1} = x_n` is built by recursion on `n`. It starts from `x_0 = 0`,
since the level `p ^ 0 = 1` is the trivial group (`level_nsmul_eq_zero`). Each later term is
chosen by the lifting step. The sequence is a point of the Tate module of `G` mapping to `b`.
The torsion of the kernel need not be finite, and no inverse-limit argument is used.

### Divisibility of points of a smooth connected group

`Langlands.AbelianScheme.exists_pow_eq_of_smooth_of_connected`: let `K` be a commutative group
scheme over `Spec k` with `k` algebraically closed, smooth over `Spec k`, with connected
underlying scheme, and let `n` be a natural number with `(n : k) ≠ 0`. Then every `k`-point of
`K` is an `n`-th power of a `k`-point.

1. The image of `n` in `Γ(Spec k, ⊤)` is a unit. So multiplication by `n` on `K` is étale, by
   `Langlands.GroupScheme.multiplication_etale_of_smooth` (module
   `Langlands.GroupScheme.SmoothMultiplicationEtale`), and in particular smooth.
2. `K` is irreducible, by `Langlands.GroupScheme.DynamicBaseConnected.irreducibleSpace_of_finiteType`
   (module `Langlands.GroupScheme.Dynamic.BaseConnectedProof`): a connected group scheme
   locally of finite type over a field is irreducible.
3. `Langlands.GroupScheme.Lie.rationalPoints_surjective_of_smooth` (module
   `Langlands.GroupScheme.Lie.SurjectiveDifferentialProof`) says that a smooth homomorphism of
   group schemes locally of finite type over an algebraically closed field, with irreducible
   target, is surjective on `k`-points. Its proof takes the open image `U` of the homomorphism
   and a `k`-point `g`, and picks a `k`-point `r` in the nonempty open `U ∩ g⁻¹U`. Lifting `r`
   and `g r` and dividing gives a lift of `g`. Applied to multiplication by `n`, it gives
   the claim by `Langlands.GroupScheme.points_multiplication`.

`exists_kernel_pow_eq` transfers this to the kernel of `q`. A `k`-point `x` of `G` with
`q(x) = 1` is the image of a `k`-point of the kernel, by the universal property
`Langlands.GroupScheme.kernelPointsEquiv`. Write that kernel point as an `ℓ`-th power, and
push the root back into `G` along the kernel inclusion. The result is an `ℓ`-th root of `x`
killed by `q`.

### Lifting points along `q`

`exists_point_lift_of_chevalleyQuotient`: every `k`-point `b` of `B` is the image of a
`k`-point of `G`. The morphism `CommGroupScheme.hom q` is smooth, hence locally of finite type,
and surjective. So `Langlands.exists_point_lift_of_locallyOfFiniteType_surjective` (module
`Langlands.AbelianScheme.AlgClosedIsogenyPointLifting`) gives a morphism `a : Spec k ⟶ G` with
`a ≫ q = b`. Composing with the structure morphisms shows that `a` is a section, which
becomes a point over `Spec k` by `Over.homMk`.

### Assembly

`chevalleyQuotientTateSurjective` applies `map_surjective_of_points` with
`T = Over.mk (𝟙 (Spec k))`, `p = ℓ` and `f = CommGroupScheme.groupHom q`. Lifting comes from
`exists_point_lift_of_chevalleyQuotient`, and divisibility in the kernel from
`exists_kernel_pow_eq` with `n = ℓ`.

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## Source

The statement is the surjectivity in the exact sequence (2.1.8) of Grothendieck, *Modèles de
Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in Mathematics 288, 1972), 2.1.5–2.1.8,
in the registered transcription `grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`.
There the source deduces the sequence from the `ℓ`-divisibility of the group `A_o^o`. The proof
here follows the same idea, `ℓ`-divisibility of the connected kernel plus lifting of points
along the quotient map. It obtains divisibility from étaleness of multiplication by `ℓ` and
irreducibility of the kernel, not from the structure of the kernel as an extension of a
unipotent group by a torus.
