# The Casimir and the shifted infinitesimal character

`CartanCasimir H` consists of a symmetric invariant complex bilinear form
\(B\) on a complex Lie algebra, nondegenerate on the Lie algebra and on
\(H\). In finite dimension `element` is the corresponding central Casimir
and `quadratic` is \(Q(f)=f(Tf)\), where \(T\) inverts the restriction of
\(B\) to \(H\).

For a split Cartan \(H\), choose a weight basis and a real-regular element
defining the positive roots. Let \(\rho\) denote the associated half sum.
`CartanCasimir.value` shows that if \(\Lambda\) is a Harish-Chandra
parameter of \(\chi\) in the sense of `IsHarishChandraParameter`, then
\[
  \chi(\Omega_B)=Q(\Lambda)-Q(\rho).
\]
In particular the chamber in this formula can be fixed independently of
the character. This form of the identity is useful when bounding the real
part of the scalar on a family of infinitesimal characters.

The proof derives the formula from `HighestWeightCasimir` and the mirror
Verma construction in `CartanVermaCenter`. The antipode fixes the Casimir.
Indeed, it reverses the two factors in each term of the basis expansion,
and passing to the dual basis gives exactly that reversed expansion.
`WeightBasis.sub_mem_vermaIdeal_rho` changes the chamber in the parameter
condition, and `WeightBasis.rho_eq` identifies the shifts for different
bases. The resulting congruence, uniqueness of the Verma scalar and
antipode invariance give the central character on a highest-weight vector
of weight \(\mu=-(\Lambda+\rho)\).

A sorted weight basis supplies a nonzero such vector. On it
`lift_casimir_apply_of_highestWeight` gives the scalar
\(\mu(T\mu)+2\rho(T\mu)\). The sum of positive weights in that lemma is
\(2\rho\) by the weight-basis formula for the half sum. Symmetry yields
\(\Lambda(T\rho)=\rho(T\Lambda)\), so expansion cancels the mixed terms
and gives the displayed formula. No real positivity of the form is used.
