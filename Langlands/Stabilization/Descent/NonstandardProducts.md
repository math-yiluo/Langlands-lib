# Weighted products and contraction at the extra places

`NonstandardProductsStatement` isolates the tensor argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.4, pp. 926–928, and its application to one Levi summand
in VII.9.6, pp. 930–931.

Fix a global pair of corresponding Levi subgroups. In the application
$U=S\setminus V$ and $M_v,M'_v$ are the spaces of stable unipotent
distributions at $v\in U$. The maps $j_v$ transport these distributions.
The bijection $b$ pairs the two finite sets of tuples of local Levi
subgroups that occur in the splitting formula. `Splits` expresses
VII.9.4 (1) on pure tensors, with local weighted functionals $a_{r,v}$
and $a'_{b(r),v}$.

For each tuple $r$, `Square` records the fixed dual centres and maps of
[NonstandardSplitting](NonstandardSplitting.md). The local and global
horizontal maps have a common clearing integer. The two vertical maps
$q_2,q_1$ make the square commute, and $q_2$ is onto with finite kernel.
The two splitting weights `first` and `second` use the same real
determinant divided by $|\ker q_1|$ and $|\ker q_2|$, respectively.
For the second expansion the tuple is pulled back along $b^{-1}$.

Assume both splitting formulas and the local comparisons of VII.9.3(ii),
$a_{r,v}(x)=c_{r,v}\,a'_{b(r),v}(j_v x)$, with $c_{r,v}$ computed from
the local horizontal maps. Then for $J=\bigotimes_v j_v$ and the
global coefficient $c$ computed from the top horizontal map,
\[
 s(x)=c\,s'(Jx).
\]
This holds on the entire algebraic tensor product.

The second conclusion uses transport $k,t$ at the retained places
on the Levi and on the ambient group, respectively. Assume the
induction maps satisfy $t\circ i=i'\circ k$. The map `contract`
sends $x\otimes y$ to $s(x)i(y)$ by linear extension. For every $z$,
\[
 t(\operatorname{contract}(s,i)(z))=
 \operatorname{contract}(s',i')\big(c\,(J\otimes k)(z)\big).
\]
This permits applying VII.9.6 (2) independently of the decomposition
chosen in (1). The statement is conditional on the displayed inputs.
It does not construct the analytic functionals or identify the global
unipotent coefficients at $S$.
