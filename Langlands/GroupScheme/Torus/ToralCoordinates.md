# Toral coordinates on the Lie algebra of a torus

Let `T` be a commutative group scheme over a field `k`. Its Lie algebra `Lie(T)(k)` is the kernel
of reduction `T(k[ε]) → T(k)`, written additively as `Additive (lieKernel T.toGrp k)` with
epsilon scaling as scalar multiplication. A character `χ : T → 𝔾_m` takes on a tangent vector
`ξ` a unit of `k[ε]` reducing to `1`, so `χ(ξ) = 1 + c ε` for a unique `c ∈ k`: the differential
`dχ(ξ)`. The module packages these differentials as coordinates
`Lie(T)(k) → Hom(X^*(T), k)` and shows that for a split torus they identify the Lie algebra with
`Hom(X^*(T), k)`, a form of the standard description `Lie(T) = X_*(T) ⊗ k` of the Lie algebra
of a split torus.

## Declarations

Namespace `Langlands.GroupScheme.ToralCoordinates`.

- `characterValue_fst`: the `k`-part of `χ(ξ)` is `1`.
- `characterValue_add_snd`, `characterValue_zero_snd`: the coefficient of `ε` in `χ(ξ)` is
  additive in the character `χ` (characters add by multiplying their values).
- `characterValue_mul_snd`, `characterValue_scale_snd`: it is additive in `ξ` for the group law
  of the kernel and multiplies by `c` under epsilon scaling by `c`.
- `coord ξ : characterLattice T →+ k`, the map `χ ↦ dχ(ξ)`.
- `toralCoord T : Additive (lieKernel T.toGrp k) →ₗ[k] (characterLattice T →+ k)`, assuming
  `[IsAffineHom T.toGrp.X.hom]`; `toralCoord_apply` unfolds it.
- `toralCoord_cocharacterTangent`: for a cocharacter `y`, the coordinates of its tangent vector
  `Lie.cocharacterTangent y` are `χ ↦ ⟨χ, y⟩`, the integral lattice pairing cast to `k`.
- `toralCoord_targetMapLinear`: for a homomorphism `f : T ⟶ T'`, the coordinate of `df(ξ)` at a
  character `χ` of `T'` is the coordinate of `ξ` at `f ≫ χ`.
- `toralCoord_bijective`: if `T` is a split torus (`IsSplitTorus T.toGrp`), `toralCoord T` is
  bijective.
- `toralCoordEquiv hT`: the resulting linear equivalence, with `toralCoordEquiv_apply` and
  `characterValue_toralCoordEquiv_symm` (the vector with coordinates `U` has `dχ = U χ`).

## Proofs

Additivity in `χ` and in `ξ` comes from multiplying the units `1 + a ε` and `1 + b ε`, whose
product is `1 + (a + b) ε`; the value `χ(ξ)` has `k`-part `1` because `ξ` reduces to the
identity. Scaling is the Library lemma that epsilon scaling acts on the `ε`-coefficient by
multiplication. The cocharacter values are `Lie.characterValue_cocharacterTangent_snd`, and
naturality is `Lie.characterValue_comp`.

For bijectivity, the Library theorem `Ngo.toralTangent` gives, for a split torus, a bijection `e`
from `Lie(T)(k)` to the `k`-algebra maps `toralAlgebra k X^*(T) → k`
(`toralAlgebra k X = Sym_k(k ⊗_ℤ X)`) such that `e ξ` sends the linear function of `χ` to
`dχ(ξ)`. Injectivity: if all coordinates of `ξ` vanish, then `e ξ` and `e 1` agree on the linear
functions, which generate the algebra (`Ngo.toralAlgHom_ext`), so `ξ = 1`. Surjectivity: a
homomorphism `U : X^*(T) → k` extends to the algebra map `Sym(k ⊗ X) → k` determined by
`1 ⊗ χ ↦ U χ`, and its preimage under `e` has coordinates `U`.
