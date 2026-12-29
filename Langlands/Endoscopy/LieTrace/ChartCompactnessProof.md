# Compact representatives for integral torus charts

`chartCompactnessReduction` proves `ChartCompactnessReductionStatement` from
the clopen cutoff and rational torus chart theorems. The argument uses only
the topology of the ground field.

## Bounding one torus

Fix a maximal rational torus and identify its Lie algebra with $F^n$. Pull
the clopen cutoffs $U(d)$ back along the differential of the inclusion.
Membership means that $d\chi(x)$ is integral for every geometric character
differential $\chi$. These linear coordinates detect nonzero vectors by
injectivity of scalar extension and bijectivity of `toralCoord` for a split
torus.

For $z\ne 0$ in the algebraic closure there is a $d\in F$ for which $dz$ is
nonintegral. Indeed, clear denominators in $z^{-1}$ to obtain a nonzero
integral $b\in F$ with $bz^{-1}$ integral. Choose $a\in F$ of valuation
greater than one in multiplicative notation. If $(a/b)z$ were integral,
multiplication by $bz^{-1}$ would make $a$ integral, contradicting integral
closedness of the valuation ring.

Let $B$ be the compact box of integral coordinates. Its closed subset $S$
where at least one coordinate equals one is covered by the complements of
the pulled-back $U(d)$, by the preceding two observations. Choose a finite
subcover. Given $x\in U(c)$ outside $B$, divide by a coordinate $a$ of
maximal valuation to get $a^{-1}x\in S$. For some $d$ in the subcover the
normalized vector misses $U(d)$. Then $d/(ac)$ cannot be integral, since
multiplication by that scalar would make every $d\chi(a^{-1}x)$ integral.
Consequently $ac/d$ belongs to the valuation ring. Thus $x$ belongs to the
continuous image of $\mathcal O_F\times S$ under $(b,v)\mapsto b(d/c)v$.
The finite union of these compact images and $B$ gives the required bound.

## Passing to rational conjugacy

Given a stable mate of a point with a torus chart, invert the geometric
conjugator and extend the chart to the algebraic closure. Naturality of the
tangent map gives the equation needed for the rational torus chart theorem.
Stable invariance keeps the mate in $U(c)$. Finiteness of rational conjugacy
classes of maximal tori supplies finitely many tori to which the preceding
bound applies. Conjugate the new chart to one of these tori. Differentiating
the conjugacy equation sends the point to that torus, and rational invariance
preserves its cutoff. The union of the resulting compact sets therefore meets
all the required rational orbits.
