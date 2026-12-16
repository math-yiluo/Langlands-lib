# From virtual centralizers to intertwiners

`virtualFrobenius_intertwiners_le_range_of_centralizers` is the product argument for two abelian schemes $A,B$ over a base of characteristic $p$. The prime-local identifications of their pullbacks use the same iterate $\varphi$ of Frobenius. Fix a Tate realization. Assume that for every abelian scheme $P$ with such an identification, each operator commuting with its virtual Frobenius lies in the image of the extended rational Tate Hom map. Then every linear map intertwining the two given Frobenius actions is in the corresponding image for $A,B$.

Write $i,j$ for the inclusions of $A,B$ into $P=A\times B$ and $a,b$ for the projections. In the prime-local category, `twist_sum` assembles the two identifications $u,v$ into
$$
 w=i\circ u\circ\varphi^*a+j\circ v\circ\varphi^*b.
$$
Its inverse uses $u^{-1},v^{-1}$ and the pullbacks of the inclusions. The product decomposition and additivity give the two inverse identities and compatibility with $a$ and $j$. By naturality of relative Frobenius these maps intertwine the virtual Frobenius actions, first in the prime-local category and then on rational Tate modules.

For a Tate intertwiner $f$ from $A$ to $B$, the operator $T(j) f T(a)$ commutes with Frobenius on $P$. Apply the hypothesis to this operator. Precomposition by $T(i)$ and postcomposition by $T(b)$ preserve the image of extended rational Hom by the composition formula on pure tensors and additivity. Since $ai=1$ and $bj=1$, the resulting map is $f$.
