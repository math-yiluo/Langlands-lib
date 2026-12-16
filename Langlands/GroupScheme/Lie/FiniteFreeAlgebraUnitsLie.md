# The Lie algebra of the unit group scheme of a finite free algebra

The module `Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie` uses the
namespace `Langlands.GroupScheme.FiniteFreeAlgebraUnits`. Let \(R\) be a
commutative ring and \(A\) an \(R\)-algebra with a finite basis `b`. Then
`groupScheme b` is the group scheme of units of \(A\) over \(\operatorname{Spec}R\),
\(S\mapsto(S\otimes_RA)^\times\), the Weil restriction
\(R_{A/R}\mathbb G_m\). For a second such algebra \(A'\) with basis `b'` and
an \(R\)-algebra map \(f:A\to A'\), `map b b' f` is the induced homomorphism of
group schemes. The module computes the Lie algebra of `groupScheme b` in the
sense of `Langlands.GroupScheme.lieKernel`: the kernel of the reduction
\(G(S[\varepsilon])\to G(S)\), with \(\varepsilon^2=0\), as an \(S\)-module.

The result is the standard identification \(\operatorname{Lie}(R_{A/R}\mathbb
G_m)=A\). It is used for the regular centralizer of \(\mathfrak{gl}_n\) in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010). There, Corollaire 3.8.3 (printed p. 49) computes the dimension of the
local Picard group through the Lie algebras of \(J_a\) and of its Néron model
\(J_a^\flat\). For \(\mathfrak{gl}_n\) these group schemes are the units of the
spectral order \(B\) and of its normalization \(B^\flat\), so the cokernel of
\(\operatorname{Lie}J_a\to\operatorname{Lie}J_a^\flat\) is \(B^\flat/B\).

## Contents

- `dualUnit y` is the unit \(1+\varepsilon y\) of \((S\otimes_RA)[\varepsilon]\),
  with inverse \(1+\varepsilon(-y)\).
- `dualNumberTensor_map_snd`: under the published isomorphism
  `Langlands.Shimura.AlgebraInvolution.dualNumberTensor`
  \(S[\varepsilon]\otimes_RA\cong(S\otimes_RA)[\varepsilon]\), the map
  \(\mathrm{id}\otimes f\) acts on the \(\varepsilon\)-coefficient by
  \(\mathrm{id}\otimes f\).
- `groupScheme_isAffineHom_of`: the instance that `groupScheme b` is affine
  over a base written `CommRingCat.of R`. It is the published
  `groupScheme_isAffineHom`, which instance search does not find for bases of
  this form.
- `algebraPointsEquiv b S` is the multiplicative equivalence between the
  points `Lie.AffinePoints (groupScheme b) S` over an \(R\)-algebra \(S\) and
  \((S\otimes_RA)^\times\), obtained from the corepresentation of the unit
  functor. `algebraPointsEquiv_affineMap` is its naturality in \(S\), and
  `algebraPointsEquiv_map` shows that `map b b' f` acts by
  \(\mathrm{id}_S\otimes f\).
- `dualCoordinates b x` are the coordinates in \((S\otimes_RA)[\varepsilon]\)
  of a point over \(S[\varepsilon]\). `mem_lieKernel_iff` says the point lies in
  the Lie kernel exactly when the constant coefficient is \(1\).
  `lieKernelPoint b y` is the point with coordinates \(1+\varepsilon y\).
- `lieKernelEquiv b : Additive (lieKernel (groupScheme b) S) ≃ₗ[S] S ⊗[R] A`
  sends a kernel point to the \(\varepsilon\)-coefficient of its coordinates.
  It is \(S\)-linear for the module structure of
  `Langlands.GroupScheme.Lie.AffineModule`.
- `lieKernelEquiv_targetMapLinear`: under `lieKernelEquiv`, the Lie algebra map
  `Lie.targetMapLinear (map b b' f) S` is
  `Algebra.TensorProduct.map (AlgHom.id R S) f`.
- `lieKernelEquivBase b : Additive (lieKernel (groupScheme b) R) ≃ₗ[R] A` is
  the case \(S=R\), composed with \(R\otimes_RA\cong A\), and
  `lieKernelEquivBase_targetMapLinear` says the Lie algebra map is \(f\) there.
- `lieCokernelEquiv b b' f` is the \(R\)-linear equivalence between the
  cokernel of `Lie.targetMapLinear (map b b' f) R` and
  \(A'/f(A)\), written `A' ⧸ LinearMap.range f.toLinearMap`.

## Proof outline

A point over \(S[\varepsilon]\) is a unit of
\(S[\varepsilon]\otimes_RA\cong(S\otimes_RA)[\varepsilon]\); it reduces to
\(1\) exactly when it has the form \(1+\varepsilon y\), and
\((1+\varepsilon y)(1+\varepsilon y')=1+\varepsilon(y+y')\). The \(S\)-module
structure on the Lie kernel scales \(\varepsilon\) by \(c\in S\), which scales
the \(\varepsilon\)-coefficient by \(c\). The homomorphism `map b b' f` is
compatible with the corepresentations, so on coordinates it is
\(\mathrm{id}\otimes f\). The cokernel equivalence is
`Submodule.Quotient.equiv` along `lieKernelEquivBase b'`, which carries the
range of the Lie algebra map onto the range of \(f\).
