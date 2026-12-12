# Central elements in the polynomial envelope of the derived subgroup

`finite_center_inter_derivedEnvelope` proves that only finitely many central
elements of the group satisfy every real polynomial equation of the
commutator subgroup. The proof extends the joint generalized eigenspace
argument of `IdentityComponentDerivedCenter` to this larger subgroup.
The extra step is the extension of a determinant identity.

Let `W` be any invariant complex subspace for left multiplication on the
complexified ambient algebra. Choose a complex linear projection onto `W`.
Include `W`, multiply by a variable ambient element, and project back to
`W`. In a basis of `W` each matrix entry is real linear in the variable.
The ring `complexPolynomialFunctions` consists of functions with real
polynomial real and imaginary parts. Taking the determinant over this
ring and commuting evaluation with the determinant gives a complex
polynomial function. On the group the projection has no effect, so this
determinant is a character. It is one on the commutator subgroup, and
the two polynomial equations expressing this equality therefore hold on
the polynomial envelope.

The central elements in question commute. Their joint generalized
eigenspaces span the complexification and are stable under the full
group. On each nonzero such space the determinant identity makes the
corresponding eigenvalue a root of unity of order bounded by the dimension
of the complexification. Only finitely many spaces are nonzero. Two
elements with the same eigenvalues on all of them differ by an element
whose left multiplication is nilpotent, hence by a nilpotent element
`m`. It commutes with its adjoint, so `m† m` is also nilpotent. Its left
multiplication has trace zero, and positivity of the involution gives
`m = 0`. Thus the finite list of eigenvalues distinguishes the elements.

This is an internal argument for realizing the semisimple factor in the
product used by Borel–Wallach, *Continuous Cohomology, Discrete Subgroups,
and Representations of Reductive Groups*, second edition (2000), proof of
II.5.4, printed p. 41.
