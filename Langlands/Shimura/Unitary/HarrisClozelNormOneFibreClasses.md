# Quadratic idèle norm classes in a regular twisted norm fibre of the norm-one group

Clozel (1991, §4.3, pp. 122–125, (4.9)–(4.14) and Lemma 4.5) sums over the adelic twisted conjugacy classes of the full adelic division group and labels them by local stable norm classes. The factorization (4.11) and the real character sum (4.12) cancel the unstable part. This module proves a derived version on the norm-one subgroup `Nd` of the Harris division group, for one regular twisted norm fibre; this version is not in Clozel's text. Quadratic idèle norm classes label the norm-one twisted classes in the fibre of a rational unit `δ`. Twisted orbital integrals give weights on these classes, and the real sign translation makes the principal classes carry half of the total weight. The division sections take `D : CentralSimpleUnitaryData E F A n`, so `n > 1`. The central-product statement does not involve the matrix size.

## Twisted conjugators in a central product

`exists_twistedConj_eq_of_centralProduct` works with a group isomorphism `d : Z × N ≃* G`, where `Z` is commutative. It assumes homomorphisms `θ` on `G` and `θN` on `N` with `θ (d (a, n)) = d (a⁻¹, θN n)`, and that `a⁻¹ * a⁻¹ = 1` forces `a = 1` in `Z`. If `twistedConj θ g (d (1, x)) = d (1, y)`, then `g = d (1, m)` for some `m : N` with `twistedConj θN m x = y`. Write `g = d (a, m)`. The twisted conjugate is `d (a⁻¹ * a⁻¹, twistedConj θN m x)`, and comparing components gives `a = 1`.

## Norm-one conjugators in the division group

`exists_normOne_twistedConj_eq` assumes `D.IsDivision` and that the division group is connected reductive. It states that a twisted conjugator in the adelic division group between two norm-one points lies in the norm-one subgroup, where it conjugates the first point to the second. The proof applies the central-product statement to `intrinsicNormOneDecomposition`, the decomposition into the intrinsic positive centre and the norm-one subgroup. On that product Clozel's involution inverts the centre (`divisionAdelicInvolution_intrinsicNormOneDecomposition`). The positive centre has real logarithmic coordinates from `positiveLogCoordinateEquiv`, so it has no nontrivial element of order two.

## Classes of fibre points

From here on `A` is central over `F`, and `δ` is a unit of `A` with regular twisted norm. Let `K` be the fixed field `regularNormFixedField` of the norm and `L` the norm centralizer field, a quadratic extension of `K`. A norm-one point `x` lies in the fibre of `δ` when the twisted norm of its real-base tensor coordinate `divisionAdelicTensorUnitsEquiv x` equals the twisted norm `N₀` of `δ` extended to the adeles of `E`.

- `exists_normOne_twistedConj_iff`: two norm-one points are twisted conjugate in `Nd` exactly when their tensor coordinates are twisted conjugate in the whole unit group of `Adeles E ⊗[E] A`, for the extended inverse involution. The forward direction uses `divisionAdelicTensorUnitsEquiv_involution`, and the converse uses `exists_normOne_twistedConj_eq`.
- `divisionNormOneFibreParameter x hx` is the unit `k` of `K ⊗[E] Adeles E` that `regularNormBaseChangeFibreEquiv` sends to the tensor coordinate of `x`. By `divisionNormOneFibreParameter_spec`, the coordinate is `regularNormBaseChangeFixedUnitsVal k * δ`.
- `divisionNormOneFibreClass x hx` is the image of `regularNormFixedIdeles k` in `QuadraticIdeleNormClass K L`, the idèles of `K` modulo norms of idèles of `L`.
- `divisionNormOneFibreClass_eq_iff`: two fibre points have the same class exactly when some `g : Nd` satisfies `twistedConj θN g x = y`. This combines `isTwistedConjugate_regularNormAdelicFibre_iff` with the previous item.
- `divisionNormOneFibreClass_signUnit_mul`: for an infinite place `w` of `K`, multiplying by `divisionRegularNormSignUnit D δ w` multiplies the class by the class of `IdeleGroup.infinitePlaceIdele w (-1)`, the idèle equal to `-1` at `w` and `1` elsewhere.

## Orbital weights

Let `f : Nd → ℂ` and let `ν` be a measure on the quotient of `Nd` by `divisionNormOneFibreCentralizer D δ`. `divisionNormOneFibreOrbitalIntegral ν f x hx` is the twisted orbital integral of `f` at the fibre point `x`. It uses `ν` carried along the equality `divisionNormOne_twistedCentralizer_eq_fibreCentralizer` of the twisted centralizer of `x` with the fibre centralizer.

For the next statements, `μG` is a left-invariant measure on `Nd`, and `μC` is a regular right-invariant Haar measure on the fibre centralizer. `ν` is compatible with `μG` and `μC`, and the division group satisfies the two hypotheses above.

- `divisionNormOneFibreOrbitalIntegral_twistedConj`: if `y` and `twistedConj θN g y` both lie in the fibre, their fibre orbital integrals agree. The proof applies `divisionNormOne_twistedOrbitalIntegral_twistedConj_eq` to the measures carried to the twisted centralizer of `y`. Their compatibility comes from `isCompatible_transportOrbitMeasures`, and `transportOrbitQuotientMeasure_trans` combines the two transports.
- `divisionNormOneFibreOrbitalIntegral_eq_of_class_eq`: fibre points with the same class have the same fibre orbital integral.
- `divisionNormOneFibreClassWeight ν f q` is the fibre orbital integral at a fibre point of class `q`, chosen by choice. It is `0` when no fibre point has class `q` (`divisionNormOneFibreClassWeight_eq_zero`). By `divisionNormOneFibreClassWeight_class`, the weight of the class of `x` is the fibre orbital integral at `x`.
- `divisionNormOneFibreClassWeight_sign_mul`: suppose that, for every fibre point `x`, the fibre orbital integral at `divisionRegularNormSignUnit D δ w * x` equals the one at `x`. Then the weights are invariant under multiplication by the class of `IdeleGroup.infinitePlaceIdele w (-1)`, whose square is `1`.
- `exists_sum_principal_divisionNormOneFibreClassWeight_eq_half`: take a real place `w` of `K` with this sign invariance. Assume that only finitely many principal classes have nonzero weight. A class is principal when it contains the principal idèle of a unit of `K` (`HasPrincipalNormClassRepresentative`). Then there is a finite set `S` of classes, consisting exactly of those of nonzero weight. The sum of the weights over the principal classes in `S` is half the sum over `S`. The field `L` contains `F`, so it is totally complex, and `w` ramifies in `L`. The statement then follows from `exists_sum_principalNormClass_eq_half`.
