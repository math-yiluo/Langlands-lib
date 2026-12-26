# Conjugating maximal tori of an integral model over the unramified integers

Let \(F\) be a nonarchimedean local field, \(O\) the valuation ring of its maximal unramified
extension (`fixedFieldIntegers F`) and \(\bar F\) its separable closure, with the map
\(O\to\bar F\) given by `unramifiedIntegersToSepClosure F`. Let \(\mathcal G\) be a reductive
group scheme over \(\mathcal O_F\). The two theorems of this module specialize the results of
[`HenselianTorusConjugator`](HenselianTorusConjugator.md) and
[`HenselianWeylLift`](HenselianWeylLift.md) to the Henselian local ring \(O\)
(`fixedFieldIntegersIsHenselian`), whose residue field is algebraically closed
(`fixedFieldResidueIsAlgClosure`).

## Conjugacy

`exists_unramifiedPoint_conj_torus_iff`: for relative tori \(i_1:T_1\to\mathcal G\) and
\(i_2:T_2\to\mathcal G\) maximal on every fibre, some \(g\in\mathcal G(O)\) satisfies
\[
 g\,i_1\big(T_1(\bar F)\big)\,g^{-1}=i_2\big(T_2(\bar F)\big)
\]
in \(\mathcal G(\bar F)\), in the form: \(x\in i_1(T_1(\bar F))\) iff
\(gxg^{-1}\in i_2(T_2(\bar F))\).

*Proof.* Apply `exists_affinePoint_conj_torus_iff` to the base change of \(\mathcal G\) and of
the two tori to \(O\) (reductivity, the torus property and fibrewise maximality are preserved by
base change) and take \(A=\bar F\) as an \(O\)-algebra. `forgetBaseChangeMulEquiv_conj_iff`
brings the conjugator back to a point of \(\mathcal G(O)\).

## Weyl lifting

`exists_unramifiedPoint_conj_eq_of_normalizes`: assume moreover that \(F\) has characteristic
zero and \(i_1\) is closed. If \(c\in\mathcal G(\bar F)\) normalizes \(i_1(T_1(\bar F))\), some
\(n\in\mathcal G(O)\) satisfies \(n\,y\,n^{-1}=c\,y\,c^{-1}\) for all \(y\in i_1(T_1(\bar F))\).

*Proof.* \(\bar F\) is infinite since \(F\) contains \(\mathbb Q\). Transport \(c\) to the base
change of \(\mathcal G\) to \(O\) (`forgetBaseChangeMulEquiv_symm_normalizes`), apply
`exists_affinePoint_conj_eq_of_normalizes` there with \(A=\bar F\), and bring the resulting point
back with `forgetBaseChangeMulEquiv_conj_eq`.
