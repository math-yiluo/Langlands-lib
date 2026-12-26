# Normalized orbital integrals in product Lie coordinates

The endoscopic target in the classical split calculation of AGIKMS,
*Local Intertwining Relations and Co-tempered A-packets of Classical
Groups*, Appendix D.3, pp. 184–185, has two factors. This derived lemma
concerns the normalization of an individual Lie orbital integral in
such coordinates. It uses `LieKernel.Kernel.J` with the square root
of the absolute Lie discriminant.

Let \(H,L,R\) be affine group schemes locally of finite type over a
nonarchimedean local field \(F\). Suppose that a continuous linear
equivalence \(e:\mathfrak h(F)\simeq\mathfrak l(F)\times\mathfrak r(F)\)
carries brackets to componentwise brackets. Write \((a,b)=e(x)\).
Then for every \(x\) the factors `lieDiscriminantFactor` satisfy
\[
 \delta_H(x)=\delta_L(a)\delta_R(b).
\]
Here the Lie discriminant uses the determinant of the adjoint
endomorphism on the quotient by its kernel.

For \(x,a,b\) regular, take Lie kernels \(Q,A,B\) for the same
additive character. `ProductQuotient` requires a measurable equivalence
from the product of the two left stabilizer quotients to the left
stabilizer quotient for \(x\). It must intertwine the orbit maps
\(g\mapsto g^{-1}\cdot x\) in the coordinates \(e\) and push the
product of the two chosen quotient measures to the one for \(x\).
Under this hypothesis, for all Schwartz–Bruhat tests \(f,g\),
\[
 J_Q(x,(f\otimes g)\circ e)=J_A(a,f)J_B(b,g).
\]
`ProductOrbitalStatement` contains these two conclusions. The
identification of the quotients and their measures is an input.
