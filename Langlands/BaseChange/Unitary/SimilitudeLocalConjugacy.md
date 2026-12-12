# Local conjugacy of regular semisimple similitudes

Let `C : SimilitudeModel S n` be a similitude model over a topological commutative ring `S`.
Its similitude group `C.G` consists of pairs `(Y, μ)` with `Y` a unit of the matrix product
`C.H` and `Y · Y† = μ`. Here `†` is the adjoint involution and `μ ∈ Sˣ` is the multiplier.
Write `twist(g) = (g†)⁻¹` for the Library automorphism `C.unitary.twist` of `C.H`.

## Auxiliary constructions

- `scalarUnit`: invertible scalars as units of `C.H`. They commute with everything
  (`scalarUnit_commute`).
- `adjoint_units`, `twist_matrixUnit`: for a similitude `y` with matrix `Y` and multiplier `μ`,
  `twist(Y) = μ⁻¹ Y`.
- `ofTwist g ρ h`: a unit `g` with `g · twist(g)⁻¹ = ρ` is a similitude with multiplier `ρ`.
  `matrixUnit_ofTwist` records its matrix.
- `twist_mem_centralizer`, `centralizerTwist y`: the twist preserves the centralizer `A` of the
  matrix of `y` in `C.H`, giving a continuous endomorphism of `A`
  (`continuous_centralizerTwist`). `scalarCentralizer y` sends invertible scalars into `A`.
- `charpolyFibre y`: the similitudes with the multiplier of `y` and the characteristic
  polynomials of `y` in every component. It is closed (`isClosed_charpolyFibre`): it is cut out
  by the multiplier, which is continuous, and by the coefficients of the component
  characteristic polynomials, which are continuous functions of the matrix entries.

## Local conjugacy

`twist_inv_mul_mem_centralizer`: if `g Y g⁻¹ = Z` with `Z` the matrix of a similitude with the
same multiplier as `y`, then `twist(g)⁻¹ g` commutes with `Y`.

`eventually_exists_conj_eq hy hU`: let `y` be regular semisimple and `U` a neighbourhood of `1`
in `C.G`. Then every `z` in `charpolyFibre y` close enough to `y` is `k y k⁻¹` for some
`k ∈ U`. The proof runs as follows.

1. The private lemma `exists_tendsto_conjugator` of
   `Langlands.BaseChange.Unitary.RegularUnitIntegrability` (opened with `open private`)
   produces units `a(z)` of `C.H` tending to `1` with `a(z) Y a(z)⁻¹ = Z`. It applies to a
   family of units converging to a regular semisimple unit with the same component
   characteristic polynomials.
2. `s = twist(a)⁻¹ a` lies in the centralizer `A` of `Y`, tends to `1`, and satisfies
   `s · twist(s) = 1`. This is the norm condition for the endomorphism `centralizerTwist`
   with `d = 2`, since `twist` is an involution.
3. `A` is commutative and has small square roots
   (`UnramifiedUnitaryDatum.hasSmallRoots_regularCentralizer`). By
   `Langlands.LocalField.HasSmallRoots.eventually_exists_coboundary`, `s = twist(c) c⁻¹`
   with `c ∈ A` close to `1`.
4. `k = a c` then satisfies `k · twist(k)⁻¹ = 1`, so `k` is a similitude with multiplier `1`
   (`ofTwist`). It is close to `1` and conjugates `y` to `z`, because `c` commutes with `Y`.

## Centralizers of regular semisimple similitudes

- `centralizerCommGroup hν`: the centralizer of a regular semisimple similitude `ν` in `C.G`
  is commutative. Its matrices commute with the matrix of `ν`, and the commutant of a regular
  semisimple unit is commutative.
- `centralizerMatrix ν`: the continuous injective homomorphism sending the centralizer of `ν`
  to the centralizer of its matrix (`continuous_centralizerMatrix`,
  `centralizerMatrix_injective`). `continuous_scalarMatrix_of_commRing` and `continuous_scalarUnit` record
  the continuity of the scalars.
- `hasSmallRoots_centralizer hν hd hS`: if `Sˣ` has small `d`-th roots, so does the
  centralizer of `ν`. Given `t` close to `1`, choose a small `d`-th root `r` of its matrix in
  the matrix centralizer and a small `d`-th root `ρ` of its multiplier in `Sˣ`. Then
  `q = r · twist(r)⁻¹ · ρ⁻¹` is close to `1`, and `q^d = 1` because
  `twist(T) = μ(t)⁻¹ T` for the matrix `T` of `t`. Hence `q = 1`. So `r` is the matrix of a
  similitude with multiplier `ρ` commuting with `ν`, and its `d`-th power is `t`.

## Provenance

Derived. For a connected reductive group over a `p`-adic field, every `G(F)`-orbit in the
`F`-points of a geometric conjugacy class is open there. Kottwitz derives this from the theory
of `p`-adic manifolds in *Harmonic Analysis on Reductive p-adic Groups and Lie Algebras* (in
Arthur, Ellwood and Kottwitz (eds.), *Harmonic Analysis, the Trace Formula, and Shimura
Varieties*, Clay Mathematics Proceedings 4, 2005), §3.2, printed p. 406. `eventually_exists_conj_eq`
is this local statement for regular semisimple similitudes. Its proof replaces the
`p`-adic-manifold argument by explicit small square roots in the centralizer.
