# Dilation of a transverse slice

Let $e$ have nilpotent adjoint operator in a finite dimensional Killing Lie algebra of dimension $d$ over a nonarchimedean local field of characteristic zero. Write $r=\operatorname{rank}(\operatorname{ad}e)$. The lemma `exists_grade` combines the normal slice and integral weight hypotheses used in `NilpotentDescentStatement`.

For $e\ne0$, Jacobson–Morozov gives a triple $(h,e,f)$. The hypotheses furnish an integral weight decomposition for $\operatorname{ad}h$ and a complement $W$ to $\operatorname{im}(\operatorname{ad}e)$ with basis $b_i$ of weights $-m_i\le0$. Near $0$ in $W$, the element $e+w$ stays nonzero. When its adjoint is nilpotent, it therefore belongs to a triple by Jacobson–Morozov. The normal slice hypothesis then gives adjoint rank strictly larger than $r$ for $w\ne0$. At $e=0$ take $h=0$, $W=L$ and all weights zero. A nonzero nilpotent point there has positive adjoint rank since the image contains the nonzero Cartan element of its triple.

Define $D_a b_i=a^{2+m_i}b_i$. Multiplicativity on basis vectors gives $D_aD_c=D_{ac}$ and $D_1=1$, so nonzero $a$ gives a linear equivalence. The diagonal determinant calculation `det_dilate` uses $\sum_i m_i=r$ from `transverse_weight_sum` to obtain
$$
\det D_a=a^{2\dim W+\sum_i m_i}=a^{2d-r}.
$$
In `lift_dilate` the weight automorphism $g$ with parameter $a^{-1}$ acts by $a^{-2}$ on $e$ and $a^{m_i}$ on $b_i$. Thus $e+D_aw=a^2g(e+w)$ for all $w\in W$. Since $g$ fixes the centre pointwise, this identity permits a change of the saturation parameter set on each dilated slice.
