# The alternating signs and the ordered block denominators

Let the ambient dimension be $2(m+1)$. Write $A$ for `EllipticCorner.alternating m`, with entry $(-1)^j$ at position $j$ in descending order. Write $L_z(u)$ for `signLabel m z u` viewed in $\mathbb C$, and $U$ for `chamberSigns hn u` in the coordinate order. If $r$ entries of $U$ are negative, `signLabel_alternating` gives

$$L_A(u)=\operatorname{shuffle}(U)\,(-1)^{\binom r2}.$$

Indeed `chamberOrder_lt_iff` shows that the half sum places the planes in reverse order. By `EllipticCorner.earlier`, each alternating sign is a product of $-1$ over strictly larger coordinates. By symmetry of the label, only negative coordinates contribute these products. The mixed pairs contribute precisely the sign of gathering the positive coordinates before the negative ones. For the pairs inside the negative block, reindex by its increasing enumeration and sum the sizes of the initial segments. This includes $r=0$.

For any $v$ with the same signature as $u$, a matching permutation identifies their negative sets. Thus `alternating_shuffle` gives $L_A(v)\operatorname{shuffle}(U)/L_A(u)=\operatorname{shuffle}(V)$. Bimultiplicativity then gives `reference_shuffle` for arbitrary reference $z$ with the additional multiplier $L_{z/A}(v/u)$.

`SignBlock.denominatorRatio` is the product of the even orthogonal denominators on the two blocks, in their inherited coordinate orders, divided by the ambient denominator. For nonzero ambient denominator, `delta_blocks` and the square of the shuffle sign identify it with the shuffle divided by the product of mixed trace differences. On circle coordinates $t$ the mixed determinant contributes the reciprocal of this product by `mixedDisc_circle` and `mixedFactor_eq_inv_cross`.

Consequently for an invariant $h$ as in `IsRotationInvariant`, `assignmentFactor_eq_ratio` proves

$$h.\mathrm{assignmentFactor}(u,v)=\langle h.\mathrm{ordinaryClass},v\rangle\,L_{z/A}(v/u)\,\frac{\delta(t_{V,+})\delta(t_{V,-})}{\mathrm{denominator}(t)}.$$

Here $t_{V,\pm}$ are restrictions to the signs of $V$. `assignmentFactor_alternating` removes the extra multiplier when $z=A$. The identity needs only nonvanishing of the ambient denominator in addition to the indicated invariant, degree and signature conditions. It makes no identification with a Whittaker normalization.
