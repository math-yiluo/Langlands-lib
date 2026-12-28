# The unit discriminant test on a hyperspecial Lie lattice

Let \(M\) be an integral model of an affine group \(G\) over a
nonarchimedean local field \(F\), with valuation ring \(R\) and residue
field \(k\). For \(x\) in `hyperspecialLattice M`, the function
`hyperspecialReduction M x hx` gives \(\bar x\) in the Lie algebra of
the special fibre. It uses the inverse of `M.lieLatticeEquiv` to lift the
given generic vector to its unique integral representative, then applies
`M.lieReduction`. The maps `GenericLie.equiv` at the two ends identify the
restricted-scalar types with the respective Lie kernels.

Assume \(G\) is locally of finite type and the model is smooth. Write
\(r_x=\dim_F\ker(\operatorname{ad}_F x)\). Then
`hyperspecial_discriminantFactor_eq_one_iff` proves
\[
  \mathrm{lieDiscriminantFactor}(F,x)=1
  \quad\Longleftrightarrow\quad
  [T^{r_x}]\det(T I-\operatorname{ad}_k\bar x)\ne 0 .
\]
The generic kernel dimension specifies the coefficient even when the
special kernel has larger dimension. This calculation does not assume
regularity of either vector. Identifying the coefficient condition with
regular semisimplicity in a particular group requires further input.

## Derivation

For an integral vector \(X\), smoothness makes `M.LieModule` finite
projective, hence free over the local ring \(R\). Apply
`Lie.smoothFibreEquiv_conj_ad` to the model's generic isomorphism and to
`M.specialFibreAlgebraBaseIso`. The resulting fibre vectors agree by
construction with `M.lieMap X` and `M.lieReduction X` in Lie kernel
coordinates. Both adjoints therefore have a common integral characteristic
polynomial by `AdjointCharpolyReduction.of_conj`. This proves
`model_adjointCharpolyReduction`.

Taking \(X\) to be the lift used to define \(\bar x\) recovers \(x\) on the
generic fibre by the inverse law of the lattice equivalence. This gives
`hyperspecial_adjointCharpolyReduction`. The displayed test now follows
from `AdjointCharpolyReduction.factor_eq_one_iff` in `LieUnitDiscriminant`.
