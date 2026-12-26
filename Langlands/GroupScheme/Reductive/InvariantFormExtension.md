# Invariant forms on a split reductive Lie algebra with prescribed toral values

Let \(G\) be a group over a field \(k\) of characteristic zero, affine and locally of finite
type, with a split pinning \(p\) (`SplitPinning G`): a split maximal torus \(T\) of the
connected reductive group \(G\) with character lattice \(X\) and root datum `p.rootDatum`.
Write \(\mathfrak g\) for `Additive (lieKernel G k)`. A tangent vector \(\xi\) of \(T\) has the
values \(U(\chi)=\) `(characterValue χ ξ.val).snd` on the characters, a homomorphism
\(U : X\to k\), and the vector `Ngo.toralVector p ξ` of \(\mathfrak g\) (its image under the
inclusion of \(T\)).

The main result, `exists_invariantForm`, extends a Weyl-invariant form on the toral Lie algebra
to an invariant form on \(\mathfrak g\). Over the complex numbers this is the classical fact
that every Weyl-invariant symmetric form on a Cartan subalgebra of a reductive Lie algebra is
the restriction of an invariant symmetric form on the whole algebra. The proof goes through invariant polynomials rather
than through a choice of root vectors: the quadratic polynomial of the toral form is Weyl
invariant, the Chevalley restriction theorem lifts it to an adjoint-invariant function on
\(\mathfrak g\), and the form on \(\mathfrak g\) is the second-order part of that function.

## Tangent vectors of the torus

For a split torus \(T\) over \(k\) and a \(k\)-algebra \(A\):

- `characterValue_fst`: a tangent vector \(\xi\) of \(T\) over \(A\) (a point over
  \(A[\varepsilon]\) above \(1\)) has character values with constant term \(1\).
- `characterValue_snd_mul`, `characterValue_snd_scale`, `characterValue_snd_map`: the
  \(\varepsilon\)-coefficient of the character value is additive in \(\xi\), linear for the
  scaling `lieKernelScale`, and natural in \(A\).
- `isToralTangent_jet`: if \(a,c : k\otimes X\to k\) agree on \(1\otimes\chi\) with the
  values of tangent vectors \(\xi,\zeta\) of \(T\), the jet \(\varepsilon_1\xi+\varepsilon_2\zeta\)
  of `InvariantSecondForm.jet` is represented, in the sense of `Ngo.IsToralTangent`, by the
  point `taylor a c` \(=\varepsilon_1a+\varepsilon_2c\) of the toral Lie algebra over
  `Test k`.
- `jet_targetMapLinear`: jets commute with the differential of a homomorphism of groups.

## Toral values

`form_toralVector`: let \(r\) be a restriction map from functions on \(\mathfrak g\) to
functions on the toral Lie algebra in the sense of `Ngo.IsToralRestriction p r` (for every
algebra and every tangent vector of \(T\), evaluating \(r\Phi\) at the corresponding toral
point is evaluating \(\Phi\) at its image in \(\mathfrak g\)). Then for every function \(\Phi\)
on \(\mathfrak g\) and \(a,c\) as above,
\[
  \operatorname{form}_\Phi(\texttt{toralVector }\xi,\texttt{toralVector }\zeta)
  = \texttt{secondCoeff}\,(r\Phi)\,a\,c ,
\]
where \(\operatorname{form}_\Phi\) is `InvariantSecondForm.form G Φ k`. Both sides are the
\(\varepsilon_1\varepsilon_2\)-coefficient of the value at the jet
\(\varepsilon_1\xi+\varepsilon_2\zeta\) (`evaluation_jet`, `jet_targetMapLinear`,
`isToralTangent_jet`).

## The extension theorem

`exists_invariantForm`: let \(q\) be a symmetric nondegenerate bilinear form on the points
\(X\to k\) with \(q(U\circ w,V\circ w)=q(U,V)\) for every element \(w\) of the Weyl group of
`p.rootDatum`. Then there is a bilinear form \(B\) on \(\mathfrak g\) that is

- symmetric and nondegenerate,
- invariant under the adjoint action of \(G(k)\):
  \(B(\operatorname{Ad}(g)x,\operatorname{Ad}(g)y)=B(x,y)\),
- invariant under the bracket: \(B([z,x],y)+B(x,[z,y])=0\),
- equal to \(q\) on toral vectors: if the tangent vectors \(\xi,\zeta\) of \(T\) have values
  \(U,V\), then \(B(\texttt{toralVector }\xi,\texttt{toralVector }\zeta)=q(U,V)\).

Proof. Choose a basis \(b\) of \(X\), which is free of finite rank
(`TorusSurjectionIsogenySection.characterLattice_free_finite`). The quadratic polynomial
`Ngo.ToralQuadraticForm.quadratic b q` is Weyl invariant
(`quadratic_mem_toralInvariants`). The Chevalley restriction theorem
`Ngo.chevalleyRestriction` gives a restriction map \(r\) with `IsToralRestriction p r`
inducing an isomorphism from the adjoint invariants `Ngo.adjointInvariants G` onto the Weyl
invariants, so the quadratic polynomial is \(r\Phi\) for an adjoint-invariant \(\Phi\). Put
\(B=\operatorname{form}_\Phi\). It is symmetric (`form_isSymm`), invariant under the adjoint
action (`form_adjoint`) and the bracket (`form_lie`), and its toral values are
\(\texttt{secondCoeff}\,(r\Phi)\,a\,c=q(U,V)\) by `form_toralVector` and
`secondCoeff_quadratic`, with \(a,c\) the \(k\)-linear extensions of \(U,V\).

Nondegeneracy follows from `InvariantFormRoots.nondegenerate_of_toral`: let \(x\) in the zero
weight space satisfy \(B(x,y)=0\) for all \(y\) there. The zero weight space is the tangent
space of \(T\) (`AbsoluteBorelOvergroup.weightSpace_zero_le_tangentSubmodule`,
`RelativeRoot.tangentSubmodule_range`), so \(x\) is the toral vector of a tangent vector
\(\xi\) of \(T\) with values \(U\). Every \(V : X\to k\) is the value of some tangent vector of
\(T\) (`Ngo.toralTangent`), so \(q(U,V)=B(x,\texttt{toralVector }\zeta)=0\) for all \(V\);
hence \(U=0\) because \(q\) is nondegenerate, so \(\xi=1\) and \(x=0\).
