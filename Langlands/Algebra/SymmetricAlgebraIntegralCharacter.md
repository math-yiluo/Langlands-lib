# Characters of a subalgebra over which a symmetric algebra is integral

The module `Langlands.Algebra.SymmetricAlgebraIntegralCharacter` works in the namespace
`Langlands.Algebra.SymmetricAlgebraCharacter`. Throughout, `k` is an algebraically closed
field and `V` a finite-dimensional `k`-vector space, with symmetric algebra
`SymmetricAlgebra k V`. A linear form \(\Lambda\) on `V` gives the evaluation
`SymmetricAlgebra.lift Λ`, the algebra map \(S(V) \to k\) extending \(\Lambda\).

## Declarations

- `exists_algHom_eq_zero_of_isMaximal`: a maximal ideal `Q` of a `k`-algebra `S` of finite type
  lies in the kernel of some `k`-algebra map \(S \to k\). The quotient \(S/Q\) is a field of
  finite type over `k`, hence finite over `k` by Zariski's lemma (Mathlib's
  `finite_of_finite_type_of_isJacobsonRing`), hence algebraic. Since `k` is algebraically closed,
  `IsAlgClosed.lift` gives a `k`-algebra map \(S/Q \to k\). This is the weak Nullstellensatz.
- `finiteType_symmetricAlgebra`: `SymmetricAlgebra k V` is of finite type over `k`, through the
  isomorphism `SymmetricAlgebra.equivMvPolynomial` with a polynomial ring in finitely many
  variables given by a basis of `V`. Only this declaration and `lift_comp_ι` drop the algebraic
  closedness of `k`.
- `lift_comp_ι`: an algebra map \(\varphi : S(V) \to k\) is the evaluation at its restriction
  \(\varphi \circ \iota\) to `V`.
- `exists_lift_eq_of_isIntegral`: let `A` be a `k`-subalgebra of `SymmetricAlgebra k V` such that
  `SymmetricAlgebra k V` is integral over `A` (`Algebra.IsIntegral A (SymmetricAlgebra k V)`).
  Then every `k`-algebra map \(\psi : A \to k\) is the restriction of an evaluation: some
  \(\Lambda : V \to k\) satisfies `SymmetricAlgebra.lift Λ a = ψ a` for every `a ∈ A`.

## Proof of `exists_lift_eq_of_isIntegral`

The kernel \(P\) of \(\psi\) is a maximal ideal of `A`, because \(\psi\) is onto `k`. The map
from `A` to \(S(V)\) is injective, so lying over for integral extensions (Mathlib's
`Ideal.exists_ideal_over_maximal_of_isIntegral`) gives a maximal ideal \(Q\) of \(S(V)\) whose
preimage in `A` is \(P\). The weak Nullstellensatz above gives \(\varphi : S(V) \to k\)
vanishing on \(Q\), and \(\varphi\) is the evaluation at \(\Lambda = \varphi \circ \iota\). For
\(a \in A\), the element \(a - \psi(a)\) lies in \(P\), so its image lies in \(Q\) and
\(\varphi(a) = \psi(a)\).

The argument is the commutative algebra in Knapp, *Representation Theory of Semisimple Groups:
An Overview Based on Examples* (1986), proof of Proposition 8.21, printed p. 224. There a free
basis of \(\mathcal H\) over \(\mathcal H^W\) (Theorem 8.19, p. 223) shows that
\(\mathcal H \ker\chi\) is proper; here integrality and lying over show it.
