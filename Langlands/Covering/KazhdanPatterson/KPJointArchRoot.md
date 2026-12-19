# A left invariant factor for the ordinary spherical correlation

Let $G$ be the infinite adelic general linear group of rank two and $U$ its standard compact subgroup. Given a compact smooth kernel $f$, `kpJointArchRoot` forms the compact smooth kernel

$$
r(g)=\int_U \overline{f(g^{-1}k)}\,dk
$$

with probability Haar measure. Theorem `kpJointArchRoot.left` gives left $U$-invariance. For any unitary representation and Haar measure $\beta$ on $G$, let $A$ denote integration against that representation. Theorem `kpJointArchRoot.square` proves

$$
 A(\mathrm{kpJointArchTest}(\beta,f)) = A(r) A(r)^*.
$$

This is an internal factorization of the bi-averaged correlation. The order of the factors follows from the convention $A(\mathrm{correlation}(\beta,f))=A(f)^* A(f)$.

The proof takes the adjoint Gårding kernel in matrix coordinates and then uses `translatedAverage` for the left average. Left invariance follows by translation in $U$. The adjoint kernel integrates to the Hilbert adjoint by `adjoint_integral` and invariance of Haar measure under inversion, transported from `kpTraceLinearHaar_inv` by uniqueness up to scale. Integrating the left average gives $P A(f)^*$ for the orthogonal projection $P$ onto $U$-fixed vectors. Indeed the integrated image is fixed by left invariance, and pairing it with a fixed vector removes the average by Fubini and left invariance of $\beta$. Finally `kpIntegratedKernel_fullAverage` compresses the integrated correlation by $P$ on both sides, yielding the stated product.
