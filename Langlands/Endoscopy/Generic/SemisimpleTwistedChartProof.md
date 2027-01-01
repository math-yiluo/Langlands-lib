# Compact transverse charts at twisted semisimple points

`semisimpleTwistedChart` proves `SemisimpleTwistedChartStatement`. We describe the coordinates first, since the two uses of the moving space have different normalizations.

## The splitting and the two charts

Let $\theta$ act on rational points by the given automorphism $\alpha$. For charts translated on the left by $s$, use $b=\alpha\circ\operatorname{Int}(s)$. Its differential $T$ is conjugate to the given semisimple differential by `Transverse.turn`. Thus the rational Lie algebra splits into the moving space $X=\operatorname{im}(T-1)$ and the fixed Lie algebra $Y=\ker(T-1)$. This argument uses semisimplicity directly and needs no further use of finite geometric outer order.

Put $A=((1-T)|_X)^{-1}$. The ordinary identification is $i(x,y)=x+y$ and the reference identification is $j(x,y)=A^{-1}x+y$. Give each summand a coordinate maximum norm and the associated Borel structure. The norms are ultrametric, proper and induce the module topologies. Write $d$ and $e$ for the rational exponential charts in the $i$ and $j$ coordinates. `Transverse.products` constructs charts which locally satisfy

$$
q(x,y)=d(x,0)d(0,y)b(d(x,0))^{-1},\qquad
r(x,y)=s\,d(x,0)d(0,y)\,s^{-1}.
$$

The identity $j(Ax-x,0)=T i(x,0)$ is what makes the first product agree to first order with $e$. `TransverseCoordinates` supplies the mixed translation estimate. The action on $X\times Y$ is the adjoint action in the $j$ coordinates. Equivariance of $e$ on chart overlaps follows from conjugation and uniqueness of the rational exponential.

## Pairing and invariant parameters

Connected reductivity in characteristic zero gives central radical for the ambient Lie algebra. `TransversePairing` gives central radical for $Y$ and a symmetric nondegenerate invariant form on the ambient algebra with $X$ orthogonal to $Y$ and nondegenerate restrictions. The adjoint action fixes the center pointwise, so it preserves this form. Pull back by $j$ for the product form and restrict to $Y$ for the fixed form. Orthogonality and $j(0,y)=y$ give the required identity between the forms.

`Transverse.parameters` evaluates all continuous invariant scalar functions after $j$. A fixed vector with the same parameters as zero is an ambient null direction. If it is nonzero, `LieTrace.nullTriple` gives an ambient triple. `Transverse.fixedTriple` uses the semisimple splitting and nilpotence of the adjoint operator to obtain a triple in the fixed algebra.

## Compact boxes and transport

For a $b$-fixed rational point $k$, its adjoint action commutes with $T$. The restrictions to $X,Y$ give a linear equivalence $a$ and a Lie equivalence $g$. On both axes they act by conjugation on exponential overlaps. The invariant form on $X$ gives $\det(a)^2=1$. For small $v\in Y$, `Transverse.smallAxes` gives both fixedness of $d(0,v)$ and nonexpansion on the two axes.

Apply `Transverse.boxes` with these bounds. This supplies the Haar normalizations, a compact open product $U\times V$ for $Q=sq$, and a compact open subgroup $P\subseteq O$ from the ordinary product chart. It also gives transport by $sks^{-1}$ whenever $g$ maps the chosen parameter neighborhood into $V$.

For small $x\in Y$, take $k=d(0,x)$. Its conjugate belongs to $P$, and `Transverse.subseries` identifies $g$ with the adjoint exponential series. Nonexpansion allows one fixed open ball about zero inside $V$ for all these $x$. For a triple in $Y$ and a nonzero scalar, `Transverse.dilation` produces the required weight action from the represented fixed subgroup. Continuity of $g$ makes $V\cap g^{-1}V$ a suitable neighborhood for this transport.
