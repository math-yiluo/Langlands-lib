# Zero root values at the restrictions of simple roots of a compatible pinning

Lean module: `Langlands.Geometry.Building.QuasiSplitChevalleySimpleZeroValue`.

## Setting

The setting is that of `QuasiSplitChevalleyZeroValueAssembly`:
- `v` is a surjective integer valuation of `k` with henselian valuation ring, and `K/k` is
  finite Galois;
- `B : IntegerValuationBuildingData v G` is building data;
- `P` is a Galois-compatible pinning whose closed torus represents the centralizer of `B.S`;
- `s : B.S → T` is the factor of `B.i` through that torus;
- `o = B.chevalleyPoint hv hH P hj hjc` is the Chevalley point;
- `o_K = henselianSplitChevalleyOrigin hv hH P` is the split Chevalley origin over `K`.

The module treats a simple root `α₀` of the pinning whose restriction `a` has `2a` not a
relative root (type R1). It constructs a rational point of `U_a(k)` of value zero at `o`. The
witness is the product of the root-group points `x_β(1)`, over the simple roots `β` in the
Galois orbit of `α₀` (the simple lifts of `a`), with the root maps `x_β` parametrized by the
pinning. These simple roots are pairwise orthogonal, so the factors commute, and the product is
Galois-fixed. This is the orbit product of root-group points in Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), (2.6.1), with all coordinates equal to `1`.

## Declarations

- `torusRestricted_orbitXp_one_eq_zero hv hH P t hE hSK a O hO hOmem hfiber hne haK hhighK`.
  Assume:
  - `O` is a nonempty finite set of pairwise orthogonal simple roots, each restricting to
    `a_K`;
  - every root restricting to `a_K` lies in `O`;
  - no root restricts to a higher multiple of `a_K`.

  Then the torus restriction of `o_K` (`torusRestrictedRootFunctionFamily`) takes the value
  `0` at `a_K` on the product `SplitPinning.orbitXp` of the points `x_β(1)`, `β ∈ O`.
  - Write the product as an ordered product (`orbitXp_eq_prod_ofFn`).
  - Each factor lies in the root group of the transported root `β` over `K`
    (`rootGroupPoints_transport_iff`).
  - Each factor has value `ω(1) = 0` at `o_K` (`chevalleyOrigin_value`,
    `chevalleyApartmentOrigin_normalizedRootValue`).
  - The published coordinate formula `torusRestrictedRootFunctionFamily_eq_of_coordinates`
    applies: when all factors of such a product over the fibre of `a_K` have the same value
    `c`, the restricted value of the product is `c`.
- `IntegerValuationBuildingData.hasZeroRootValue_chevalleyPoint_of_simple_of_two_not_mem hv hH
  P B hj hjc α₀ a hα₀ h2`. Let `α₀` be a simple root restricting to `a`, with `2a` not a
  relative root. Then `o` has a zero root value at `a`.
  1. Let `O` be the set of simple roots restricting to `a_K`. It is stable under the Galois
     action (`restrictMap_comp_root_action`).
  2. Two distinct roots of `O` are orthogonal. Their pairing is nonpositive, because they are
     simple. A negative pairing would make their sum a root
     (`root_add_root_mem_of_pairingIn_neg`) restricting to `2a_K`, so `2a` would be a relative
     root. They are not opposite, because `2a ≠ 0`.
  3. The product `orbitXp` of the points `x_β(1)` over `O` is fixed by every Galois element
     (`orbitXp_rationalConjugate`) and lies in the root group of `a` over `K`
     (`orbitXp_mem_rootGroupPoints`). By `exists_mem_rootGroupPoints_of_fixed` it is the scalar
     extension of a point `X ∈ U_a(k)`.
  4. The value of `o` at `X` is the torus restriction of `o_K` at the product. By definition of
     `chevalleyRootFunctionFamily` this restriction is taken along `s_K` and then to rational
     points (`RootFunctionFamily.fieldRestrict_apply`).
  5. The previous theorem applies. Every root over `a_K` is a Galois translate of `α₀`
     (`exists_action_eq_of_restrict_eq`), hence in `O`. No root restricts to `n • a_K` with
     `n ≥ 2`, by `eq_one_or_two_of_nsmul_mem` and `h2`.
