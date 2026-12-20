# Completing a skew nilpotent by an Euler element

`skewTriple` proves `SkewTripleStatement` for a finite-dimensional algebra
$A$ over a field of characteristic zero. For the given unit $b$ and
product-reversing involution $\sigma$, skewness means $\sigma(x)b+bx=0$.
Given a skew nilpotent $e$, we seek skew $h,f$ with $f$ nilpotent and

$$[e,f]=h,\qquad [h,e]=2e,\qquad [h,f]=-2f.$$

If $e=0$ take $h=f=0$. Otherwise consider $D=[e,-]$ on the ambient algebra. In the nondegenerate
pairing $(a,c)\mapsto T(ac)$, cyclicity makes $D$ skew and $D^2$
self-adjoint. A dimension count identifies the image of $D^2$ with the
orthogonal complement of its kernel.

If $D^2a=0$, then $e$ commutes with $[e,a]$. Apply
`Langlands.LinearAlgebra.nilpotentCommutatorProduct` to the left
multiplication operators of $e,a$. This makes left multiplication by $ea$ nilpotent.
Applying a vanishing power to $1$ shows that $ea$ is nilpotent, so
$T(ae)=T(ea)=0$. Thus there is $z$ with $D^2z=e$.

Write $w=b^{-1}\sigma(z)b$. Applying $\sigma$ to $bw=\sigma(z)b$ gives
$\sigma(w)b=bz$ for either sign of $\sigma(b)$. Hence $v=w-z$ is skew.
Since $e$ is skew, $\sigma(x)b=by$ implies $\sigma(Dx)b=bDy$.
Applying this twice gives $bD^2w=\sigma(e)b=-be$, hence $D^2w=-e$.
Consequently $h=Dv$ satisfies $[h,e]=-D^2v=2e$.

The skew elements form a Lie subalgebra, and $D$ restricts to a nilpotent
operator there. The Euler element $h$ lies in its image. Applying
`Langlands.Algebra.exists_isSl2Triple_of_euler_mem_ad_range` in this
subalgebra yields a skew lowering operator $f$. The commutator with $h$
acts on $f^n$ by $-2n$. If every power were nonzero this would give
infinitely many distinct eigenvalues in finite dimension. Thus $f$ is
nilpotent.
