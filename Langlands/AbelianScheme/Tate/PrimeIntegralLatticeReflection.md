# Reflection of prime-local integrality

Let \(A\) and \(B\) be abelian schemes over a connected locally Noetherian
base on which \(p\) is invertible. A rational homomorphism \(r:A\to B\) that
takes \(T_p(A)\) into \(T_p(B)\) at one algebraically closed geometric point
has an actual numerator with denominator coprime to \(p\). Consequently
\(r\) is the image of a morphism in \(\operatorname{Hom}(A,B)\otimes\mathbf Z_{(p)}\).

This is the single-prime version of the argument in
`Langlands.AbelianScheme.Tate.ConnectedIntegralLatticeReflectionProof`. First
choose an actual representative \(f=Nr\) and write \(N=p^kd\) with \(d\)
coprime to \(p\). The injective map from the integral Tate module to the
rational Tate module shows that the image of \(T_p(f)\) lies in
\(p^kT_p(B)\). Surjection onto the \(p^k\)-torsion points gives vanishing on
these points. `kernel_comp_eq_one_of_levelMap_eq_zero` passes this equality
from the geometric point to the finite étale kernel of \([p^k]\).
`GroupScheme.IsogenyFactorization.lift` divides \(f\) by \([p^k]\), giving an
actual representative of \(dr\). The last step inverts \(d\) in
\(\mathbf Z_{(p)}\). `homPOfPrimeImage` chooses a localized representative,
and `homPToHom0_homPOfPrimeImage` identifies its rationalization with \(r\).
