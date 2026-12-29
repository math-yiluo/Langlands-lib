# Holomorphic continuation in all block parameters

The analytic notion `LeviParabolic.HolomorphicEntryAt` takes one ordered
pair in `SameLeviFamily.HolomorphicAt`. Each flat input must give, near
the specified point, a finite combination of flat outputs with analytic
coefficients. We derive the common-Levi version of the regularity argument
for the general linear block operators in the setting of AGIKMS v3 §1.7,
Theorem 1.8.1 and §§2.1–2.4. The Weyl lift and its translation to the
pulled back parabolic are the ones used in `BlockFlatExpansion`.

The test lemma evaluates at a compact element and then applies an
algebraic linear functional. This gives an analytic scalar function since
the flat factors are constant on the compact subgroup. If two such entries
agree frequently at the point, uniqueness of the scalar limits, separation
by the algebraic dual and Iwasawa decomposition give equality there on
all flat inputs. Flat extension on the source then gives equality of maps.

`standard_extensions` uses compact parameter transport starting at any
parameter. `holomorphic_commonEntry` fixes the compact input, returns the
polynomial numerator to the permuted fiber at zero by a linear left inverse
of restriction and expands it as an entire finite sum. On extending back,
inverse tensor reindexing and translation by the integral representative
preserve flatness. The denominator is nonzero at the point under consideration.
Thus any scalar multiplier analytic there gives a holomorphic entry. This
argument varies all block parameters simultaneously.

For irreducible tempered blocks `regularDirect_holomorphic` applies this to
the normalized presentation and the shifted ratio of `BlockRegularCorrection`.
`value_of_open` identifies the value at zero of any holomorphic entry agreeing
with `balancedDirect` on an open set whose closure contains zero. Intersecting
with the dense open joint regular locus leaves zero in the closure, so the
test lemma applies. `value_of_sameLevi` uses this for a supplied normalized
family whose selected unnormalized entry is `direct` and whose divisor
there is the inverse gamma product. It identifies that entry at zero with
the transport of `jacquetValue`. The divisor specifies the Whittaker
normalization. Identifying the answer with the prescribed normalized block
operator itself uses the additional matching conditions in `BlockJacquetCocycle`.
