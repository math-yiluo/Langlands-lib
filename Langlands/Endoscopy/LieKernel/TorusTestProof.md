# The Fourier kernel of a torus (proof)

The module `Langlands.Endoscopy.LieKernel.TorusTestProof` proves
`Langlands.Endoscopy.LieKernel.TorusTestStatement` (module
`Langlands.Endoscopy.LieKernel.TorusTest`) as the theorem
`Langlands.Endoscopy.LieKernel.torusTest`, in the statement's universe `u`. The auxiliary
lemmas live in the namespace `Langlands.Endoscopy.LieKernel.TorusTestProof`.

## Statement

Let `F` be a nonarchimedean local field of characteristic zero and `T` a torus over `F`
(`GroupScheme.IsTorus`), affine and locally of finite type. The statement asserts:

1. every `x` in the rational Lie algebra `Space T` is `Regular`, its discriminant factor
   `lieDiscriminantFactor F x` is `1` and its Weyl order `weylOrder T x` is `1`;
2. for every unitary additive character `ψ` and every Haar measure `dg` on `T(F)` there is a
   `Kernel T ψ` with group measure `dg` satisfying `IsKernel`;
3. every `P : Kernel T ψ` satisfying `IsKernel` has, for every normalization `N` (constants
   `a`, `b(x)` comparing the group measures with the self-dual additive measures through the
   exponential, see [Analysis](Analysis.md)), the orbital integrals
   `P.J x f = (a / b(x)) · f(x)`, and its Fourier kernel is
   `P.iHat x z = ψ(B(x, z))`, where `B = P.pairing.form`.

Existence in item 2 is proved by writing down the kernel: the module does not use a general
existence theorem for kernels.

## Proof

### Commutativity

`IsTorus.isCommMonObj` makes the group scheme commutative. Then any two points with values in
the same test object commute (`commute_points`). The adjoint action is conjugation
(`adjoint_val`), hence trivial (`adjoint_apply_eq`), and rational points act trivially on
`Space G` (`smul_eq`). The scheme-theoretic centralizer of every Lie element `X` is the whole
group (`elementCentralizer_eq_top`), so every `Y` lies in the Lie algebra of that centralizer.
By `mem_elementCentralizerLie_iff_adjointDifferential_self` the adjoint differential of `X`
sends `Y` to `0`, and by `adjointDifferentialLieHom_apply_bracket` this value is `⁅X, Y⁆` in
finite coordinates; so the Lie algebra is abelian (`lie_eq_zero`).

### Discriminant, Weyl order, regularity

If `ad x = 0`, the kernel of `ad x` is everything, so the quotient on which the
discriminant is the determinant of `ad x` is zero and `lieDiscriminant F x = 1`
(`lieDiscriminant_eq_one`); hence `lieDiscriminantFactor F x = 1`
(`lieDiscriminantFactor_eq_one`). Since rational points act trivially, every stabilizer
`torus G x` is the full group (`torus_eq_top`), its normalizer is the full group too, and the
left quotient defining `weylOrder` is a singleton (`leftQuotient_subsingleton`,
`card_leftQuotient_eq_one`, `weylOrder_eq_one`). Every centralizer `Cartan G x`, the kernel of
`ad x`, is the whole Lie algebra (`cartan_eq_top`).

For regularity (`regular`): the discriminant is `1 ≠ 0`; the torus with its commutative
structure is a maximal torus of itself through the identity (`Geometry.Building.isMaximalTorus_id_of_isTorus`: a closed
subtorus containing it is identified with it by cancelling the monomorphism); and the element
centralizer, being the whole group, is represented by the identity
(`SubgroupFunctor.top_isRepresentedBy_id`).

### Quotient by the full subgroup

For a subgroup `P = ⊤` of a locally compact group with a Haar measure `dg` and an
`OrbitMeasure dg P` (a Haar measure `dh` on `P` and a compatible measure `ν` on the left
quotient):

- `ν` has finite total mass, the quotient being a singleton (`orbitMeasure_univ_lt_top`);
- the image of `dh` under the inclusion is a Haar measure (`isHaarMeasure_map_val`);
- `dg = ν(univ) • dh.map Subtype.val` (`orbitMeasure_eq_smul_map`). By uniqueness of Haar
  measure, `dg = c • dh.map Subtype.val` with `c = haarScalarFactor`. Applying the quotient
  integral formula to a continuous compactly supported function `φ ≥ 0` with `φ(1) = 1`
  (Urysohn), whose quotient average is the constant `∫ φ d(dh.map val) > 0`, gives
  `ν(univ) · ∫ φ = c · ∫ φ`, so `ν(univ) = c`.

### Orbital integrals and the normalization constants

Fix a kernel `P` on the torus.

- `dx_haar`: the self-dual measure `P.dx` of `(v, w) ↦ ψ(B(v, w))` is an additive Haar
  measure.
- `map_dZ`: since `Cartan G x` is the whole Lie algebra, the self-dual measure `P.dZ x` of the
  restricted pairing is carried to `P.dx` by the inclusion
  (`map_selfDualMeasure_pairing_of_modulus_eq_one` with `LinearEquiv.ofTop`, of determinant
  `1`). Consequently integrals and integrability over `Cartan G x` against `P.dZ x` are those
  over `Space G` against `P.dx` (`integral_dZ`, `integrable_dZ`).
- `J_eq`: the orbit function of `x` is the constant `f(x)`, and the discriminant factor is
  `1`, so `P.J x f = ν_x(univ) · f(x)` with `ν_x` the quotient measure at `x`.
- `measureReal_univ`: for every normalization `N`, `ν_x(univ) = a / b(x)`. Take a small open
  neighbourhood `W'` of `0` in `Cartan G x` inside both exponential neighbourhoods of `N`
  (`CartanExponentialProof.exists_small`, which also gives `0 < P.dZ x W' < ∞`) and its image
  `W` in `Space G`. The ambient comparison gives `a · P.dx(W) = dg(E)` and the toral one
  `b(x) · P.dZ x (W') = dh(E)`, with `E` the set of exponentials of `W`. With
  `P.dx(W) = P.dZ x (W')` (from `map_dZ`) and `dg = ν_x(univ) • dh.map val`, cancelling
  `P.dZ x (W')` yields `a = ν_x(univ) · b(x)`.

Together these give item 3's first formula: `P.J x f = (a / b(x)) · f(x)`.

### Coherence and the Cartan transversal

The identity sends every stabilizer onto every other (`sendsTorus_one`). For a coherent system
of measures the images of the torus measures under the inclusion therefore agree, and by
`orbitMeasure_eq_smul_map` all total masses `ν_x(univ)` are equal (`measure_univ_eq`),
comparing both sides on a compact neighbourhood of `1`, which has positive finite Haar
measure. The point `0` alone is a transversal of regular centralizers (`torusCartans`).
Conversely every transversal `C : Cartans G` has exactly one point: `covers` gives a point and
`unique`, applied with `g = 1`, identifies any two. So every Weyl sum reduces to an integral
over `Space G` (`weylSum_iff`: `P.WeylSum C φ v` holds exactly when `φ` is `P.dx`-integrable
and `v = ∫ φ dP.dx`), using `weylOrder = 1`, `integral_dZ` and `integrable_dZ`.

### The Fourier kernel (`iHat_eq`)

Let `P` satisfy `IsKernel`, choose a normalization, and let `c = ν_x(univ) ≠ 0`; by
`measure_univ_eq`, `P.J y f = c · f(y)` for all `y`. The Cartan expansion for the transversal
`torusCartans`, with `P.hat f (x) = ∫ ψ(B(x, y)) f(y) dP.dx(y)`, gives after cancelling `c`

`∫ ψ(B(x, y)) f(y) dP.dx(y) = ∫ f(y) P.iHat x y dP.dx(y)` for every test function `f`.

Both `y ↦ ψ(B(x, y))` (the bicharacter is locally constant,
`isSelfDualBicharacter_pairingCharacter`) and `y ↦ P.iHat x y` (field `locallyConstant` of
`IsKernel`, all points being regular) are constant near `z`. Choose a compact open subgroup
`L` (from `CompactOpenExhaustion.exists_subset`) with both constant on `S = z + L`, and take
`f` the indicator of `S`. Both sides become `P.dx(S)` times the values at `z`, and
`P.dx(S) > 0` since `S` is a nonempty open set, so `P.iHat x z = ψ(B(x, z))`.

### Existence (`exists_kernel`)

Fix `ψ` and a Haar measure `dg`.

- Pairing (`basisPairing`): `B` is the bilinear form with identity Gram matrix in the basis
  `Module.finBasis F (Space G)`. It is symmetric (`Matrix.isSymm_toBilin_iff_isSymm`,
  `Matrix.isSymm_one`), nondegenerate (`Matrix.nondegenerate_toBilin_iff`, determinant `1`)
  and invariant because the adjoint action is trivial.
- Measures: `orbitMeasures` (with `IsTorus.isConnectedReductive`) gives a coherent system `m`
  for `dg` such that each self-dual Cartan measure is an additive Haar measure satisfying
  `CartanExponential` with the torus measure of `m`.
- The kernel is `P = ⟨B, dg, m, (x, z) ↦ ψ(B(x, z))⟩`.
- Normalization: `ambientExponentialExists` gives `a > 0` with
  `AmbientExponential G (a • P.dx) dg`; with `b = 1` the toral condition is the one from
  `orbitMeasures`.

The fields of `IsKernel`: reductivity from `IsTorus.isConnectedReductive`; coherence from `m`;
the transversal `torusCartans`; Weyl orders `1 > 0`; Haar property of `P.dZ x` from
`orbitMeasures`; the normalization above. Convergence: the orbit function is constant and the
quotient measure finite (`orbitMeasure_univ_lt_top`). Write `c` for the common total mass
(`measure_univ_eq`), so `P.J z f = c · f(z)` and, for every normalization `N'`,
`a' / b'(z) = c` (`measureReal_univ`). Weyl integration: by `weylSum_iff` it reduces to
`∫ f = ∫ (b'(z) / a') · (a' / b'(z)) · f(z)`, the integrand being `f` itself, which is
integrable as a continuous compactly supported function. Zero extension holds vacuously, all
points being regular; local constancy is that of the bicharacter; invariance follows from
`smul_eq`. Representation: the density is `c · ψ(B(x, z))`, the integrand is continuous with
compact support, and `P.J x (P.hat f) = c · ∫ ψ(B(x, y)) f(y) dP.dx(y)` is the required integral.
Expansion: by `weylSum_iff` it is the same identity, with integrand `c · f(z) · ψ(B(x, z))`.

### Assembly

`torusTest` combines `regular`, `lieDiscriminantFactor_eq_one` with `lie_eq_zero`,
`weylOrder_eq_one`, `exists_kernel`, `J_eq` with `measureReal_univ`, and `iHat_eq`.

## Sources

The statement specializes the conventions of J.-L. Waldspurger, *Une formule des traces locale
pour les algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46, and *Le lemme fondamental
implique le transfert* (1997), §1.1, pp. 153–154, as described in [TorusTest](TorusTest.md).
The proof is a direct verification for a torus, where the group acts trivially on its Lie
algebra; it follows no particular published argument.
