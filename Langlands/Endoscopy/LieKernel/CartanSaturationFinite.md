# Finiteness of restrictions to the centre

Let $L$ have nondegenerate Killing form. Suppose $T$ is abelian, $T=\ker(\operatorname{ad}y)$,
and the discriminant of $y$ is nonzero. `Descent.finite_representatives` gives a finite list of
automorphisms $a$ of $L$ carrying $T$ into a fixed Lie subalgebra $H$. Whenever an automorphism
$e$ satisfies $Z(H)\subseteq eT\subseteq H$, some $a$ on the list agrees with $e$ in the sense that
$a^{-1}|_{Z(H)}=e^{-1}|_{Z(H)}$. The restriction to the centre is what matters for descending
saturations defined by automorphisms fixing the centre pointwise.

First, $T$ contains no nonzero element $x$ with nilpotent adjoint. By
`Langlands.exists_lie_eq_of_isNilpotent_ad` write $x=[h,x]$. By `WeylLinear.isCompl_ker_range`
we can split $h$ along $T$ and the range of $\operatorname{ad} y$. The former component commutes
with $x$. The latter has bracket with $x$ in the same range since $x$ commutes with $y$. Thus $x$
lies in both summands and vanishes.

For a fixed characteristic polynomial $p$, only finitely many $x\in T$ can have adjoint
characteristic polynomial $p$. Indeed the adjoints generate a commutative finite-dimensional
algebra $A$ in the endomorphisms of $L$. By Cayley–Hamilton their images in each prime quotient
of $A$ are roots of $p$, hence have finitely many possible values. The algebra is Artinian so
there are finitely many prime ideals. Equal tuples of residues give a difference in the nilradical,
and the preceding paragraph applied to the difference of the two elements gives equality.

Finally the characteristic polynomial of the adjoint is preserved by Lie automorphisms.
Apply the finiteness assertion to the inverse image of each member of a basis of $Z(H)$ and choose
one representative for each realized tuple. Equality on the basis gives equality on the centre.
