# Reduced norms from finite intermediate fields

`Langlands.CentralSimple.reducedNorm_one_tmul_algEquiv` compares the
reduced norms of two central simple algebras along an algebra equivalence.
A splitting chart of the target over an algebraic closure pulls back to a
chart of the source. The two reduced norms extend to the determinants of
the same matrix, and injectivity of the field embedding gives equality over
the ground field.

`reducedNormUnits_surjective_of_finite_stages` concerns an algebraic extension
\(K/k\) and a central simple \(K\)-algebra \(A\). Suppose reduced norm on
units is surjective for each central simple algebra of the same reduced
degree as \(A\) over each finite intermediate field of \(K/k\). Then it is
surjective for \(A\) over \(K\).

Given a target unit, `exists_finite_stage` chooses a finite intermediate
field \(F\) containing its value and a central simple \(F\)-algebra \(B\)
whose scalar extension is \(A\). The equivalence preserves dimension after
extension, so \(B\) has the required reduced degree. Choose a unit with the
prescribed reduced norm over \(F\), extend it to \(K\), and apply the algebra
equivalence to \(A\). Naturality under extension of coefficients, compatibility
with base change, and `reducedNorm_one_tmul_algEquiv` identify its norm with
the target unit.
