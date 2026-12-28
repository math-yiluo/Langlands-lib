# Centralizer dimension under hyperspecial reduction

For a Lie algebra over \(F\), `lieCentralizerDimension F x` is
\(r_F(x)=\dim_F\ker(\operatorname{ad}x)\), used here for finite-dimensional
Lie algebras. Let \(M\) be a smooth integral model of an affine group over
a nonarchimedean local field \(F\) with residue field \(k\). For \(x\) in
the hyperspecial lattice write \(\bar x\) for `hyperspecialReduction M x hx`.
Then `hyperspecial_lieCentralizerDimension_le` gives
\(r_F(x)\le r_k(\bar x)\).

For \(G\) locally of finite type, `hyperspecial_factor_eq_one_iff_dimension`
gives the more precise criterion
\[
  \mathrm{lieDiscriminantFactor}(F,x)=1
  \quad\Longleftrightarrow\quad
  r_F(x)=r_k(\bar x)\ \text{ and }\ D_k(\bar x)\ne0.
\]
Here \(D_k\) is `lieDiscriminant`, the determinant on the quotient by
the kernel of the adjoint. In particular the dimension condition cannot
be dropped just because this quotient determinant is nonzero. For the
zero vector, for example, the quotient is zero-dimensional. The
criterion is independent of any identification of a centralizer with
a maximal torus.

## Derivation

* `finrank_ker_baseChange_le_of_flat` uses the image factorization of a
  finite free endomorphism over a PID. The image is free. Its inclusion
  remains injective over a flat field extension of the base ring, whereas
  its rank can only decrease after tensoring with any other field. The
  surjection onto the image stays surjective over both fields. Rank and
  nullity give the desired inequality. This is the PID version of the
  argument of `DefectSpecialization.kernel_le` in
  `AlgebraicGeometry/FibrewiseDefectSpecialization/Linear`.
* Conjugation transports kernels by linear equivalences.
  `model_lieCentralizerDimension_le` applies the resulting comparison to
  the integral adjoint using `Lie.smoothFibreEquiv_conj_ad` on both fibres.
  Lifting \(x\) through `M.lieLatticeEquiv` gives the stated inequality.
* The kernel contributes a factor \(T^{\dim\ker A}\) to the characteristic
  polynomial of \(A\), by restriction to the kernel and passage to the
  quotient. Thus a nonzero special coefficient at \(r_F(x)\) forces
  \(r_k(\bar x)\le r_F(x)\). With equality, `lieDiscriminant_eq_signed_coeff`
  identifies this coefficient up to sign with \(D_k(\bar x)\).
  `AdjointCharpolyReduction.factor_eq_one_iff_dimension` combines these
  observations with the unit coefficient test, and
  `hyperspecial_adjointCharpolyReduction` supplies its hypothesis.
