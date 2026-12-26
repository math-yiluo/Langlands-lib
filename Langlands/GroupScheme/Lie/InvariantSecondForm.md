# The second-order form of a function on the Lie algebra

Let \(G\) be an affine group scheme over a commutative ring \(R\). The functions on the Lie
algebra of \(G\), viewed as a vector scheme, form `functionAlgebra G`, the symmetric algebra of
the cotangent space `identityCotangent G`; a tangent vector \(x\) with coefficients in an
\(R\)-algebra \(A\) gives the \(R\)-linear functional `kernelFunctional G A x` on the
cotangent space, and `evaluation G A x` evaluates functions at \(x\).

For a function \(\Phi\), this module defines the bilinear form `form G Φ A` on
\(\mathfrak g_A\) = `Additive (lieKernel G A)` as the second-order part of \(\Phi\) at the
origin, polarised:
\[
  \operatorname{form}(x,y) = \text{coefficient of }\varepsilon_1\varepsilon_2
  \text{ in }\Phi(\varepsilon_1x+\varepsilon_2y),
\]
computed in \(A[\varepsilon_1,\varepsilon_2]/(\varepsilon_1^2,\varepsilon_2^2)\) =
`Test A`. For an adjoint-invariant \(\Phi\) the form is invariant under the adjoint action and,
over a field, under the bracket.

## The form

- `form G Φ A` is `secondForm Φ (kernelFunctional G A)` of
  `Langlands.Algebra.SymmetricAlgebraJet`; `form_apply` unfolds it to
  `secondCoeff Φ (kernelFunctional G A x) (kernelFunctional G A y)`.
- `form_isSymm`: it is symmetric.
- `form_naturality`: for an \(R\)-algebra map \(f : A\to B\),
  \(f(\operatorname{form}_A(x,y))=\operatorname{form}_B(f_*x,f_*y)\), where \(f_*\) is
  `lieKernelMapLinear G f`. This is `map_secondCoeff` together with the naturality of the
  kernel functional (`kernelFunctional_naturality`).

## Jets of tangent vectors

- `inclusion A` is the constant inclusion \(A\to\) `Test A`; `firstUnit A` and
  `secondUnit A` are \(\varepsilon_1\) and \(\varepsilon_2\).
- `jet G u v` is the tangent vector \(\varepsilon_1u+\varepsilon_2v\) of \(G\) over `Test A`.
- `kernelFunctional_jet`: its kernel functional is
  \(\varepsilon_1\kappa(u)+\varepsilon_2\kappa(v)\) (`firstSecond`), so
  `evaluation_jet`: \(\Phi(\varepsilon_1u+\varepsilon_2v)\) is `taylor (κ u) (κ v) Φ`, and
  `form G Φ A u v` is its \(\varepsilon_1\varepsilon_2\)-coefficient.
- `adjoint_jet`: for \(g\in G(A)\), the adjoint action of the image of \(g\) in
  \(G(\texttt{Test }A)\) sends \(\varepsilon_1x+\varepsilon_2y\) to
  \(\varepsilon_1\operatorname{Ad}(g)x+\varepsilon_2\operatorname{Ad}(g)y\), since the adjoint
  action is linear over `Test A` and natural in the algebra.

## Invariance

- `form_adjoint`: if \(\Phi\in\) `Ngo.adjointInvariants G`, that is
  \(\Phi(\operatorname{Ad}(g)x)=\Phi(x)\) for all algebras \(A\), \(g\in G(A)\) and
  \(x\in\mathfrak g_A\), then
  \(\operatorname{form}_A(\operatorname{Ad}(g)x,\operatorname{Ad}(g)y)=\operatorname{form}_A(x,y)\).
  Apply the invariance of \(\Phi\) over `Test A` to the jet \(\varepsilon_1x+\varepsilon_2y\)
  and use `adjoint_jet`.

Over a field \(k\), with \(G\) locally of finite type:

- `adjoint_firstOrder`: a tangent vector \(u\in\mathfrak g\) is a point of \(G\) over the dual
  numbers \(k[\varepsilon]\), and it acts on a constant vector \(x\) by
  \(\operatorname{Ad}(u)x=x+\varepsilon[u,x]\). This combines `adjoint_constant_eq` with the
  identification of the differential of the adjoint representation with the bracket
  (`adjointDifferentialLieHom_apply_bracket`).
- `form_lie`: for \(\Phi\in\) `Ngo.adjointInvariants G`,
  \(\operatorname{form}([z,x],y)+\operatorname{form}(x,[z,y])=0\). Apply `form_adjoint` over
  \(k[\varepsilon]\) with \(g=z\) to the constant vectors \(x,y\), expand with
  `adjoint_firstOrder`, move the form back to \(k\) with `form_naturality`, and compare the
  coefficients of \(\varepsilon\).
