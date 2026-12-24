# Regular points approaching a chamber wall

This is an internal specialization argument for AGIKMS v3, §1.7 and Theorem 1.8.1, pp. 24–27, in the spirit of the coefficient comparison of §2.1, pp. 36–38. It applies when the comparison is available arbitrarily close to the wall on the convergent side. The Baire argument lets the Jacquet forms use only one affine line even if two presentations of the operators have different open dense regular domains.

For $H\ne 0$ and $x(H)=0$, an `Approach` to $x$ for a meromorphic family consists of an affine line $\nu$ through $x$ with $\nu(z)(H)=z$ and a sequence $t_n$ in the right half-plane tending to zero, with all $\nu(t_n)$ regular. `exists_approach` can impose membership in an additional open dense set $D$. The maps $d\mapsto x+d/(n+1)$ are open and continuous. By Baire in the finite dimensional complex parameter space the preimages of the common regular set have dense intersection. Choose $d$ there with $\Re d(H)>0$. Then $\nu(z)=x+z\,d/d(H)$ and $t_n=d(H)/(n+1)$ work. No regularity along the full line is needed.

`whittaker_of_limit` uses an assigned `RegularAt` value of the family $A$ at $\nu(0)$ and a regular sequence tending there. Suppose the inducing representation is unitary, the target inducing representation is admissible, both families of forms satisfy `LineForms`, and the scalar-corrected equation

$$ c(t_n)\,\Omega'_{t_n}(A(\nu(t_n)) f_n)=\Omega_{t_n}(f_n) $$

holds eventually on flat translates $f_n$ of compact-finite vectors, with $c(t_n)\to 1$. The regularity tests give limits against Hilbert space functionals. `LineForms.pairing` passes these limits through finite sums and products to the moving target form. The source evaluation is continuous by analyticity. Uniqueness of limits gives the equation at zero on compact-finite vectors. Smooth continuity at zero and density give the literal functional equation on the entire smooth induction.
