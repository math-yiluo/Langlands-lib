# Pairing the outer parts of a regular string

The theorem `evenChain` proves `EvenChainStatement`. Put $m=k+1$, let $B$ be
the form `EvenOrthogonal.form m d` and $X$ the given nilpotent element of
`lieSpace m d` with $X^{2m}\ne0$. The matrices have size $2m+2$.

## The string (`EvenChain.string`)

The bound in `evenRegularRank` gives $X^{2m+1}=0$. With the Gram matrix
`EvenOrthogonal.gram m d`, which is invertible and symmetric by
`EvenLowerRank.gram_unit` and `EvenLowerRank.gram_symm`, the matrix
transpose as involution and the ordinary matrix trace, `skewTriple` completes
$X$ to skew matrices $H,L$ satisfying the $\mathfrak{sl}_2$ relations. The
hypotheses of `skewTriple` on the trace hold since nilpotent matrices have
trace zero and the trace pairing is nondegenerate. Then `regularString`,
applied with the identity field map, $n=2m$ and the case of codimension one
($2m+2=n+2$ with $n>0$), gives a vector $v_0$ and $c\ne0$ such that
$v_i=X^iv_0$ satisfy
$$
 B(v_i,v_j)=\begin{cases}(-1)^ic,& i+j=2m,\\ 0,&\text{otherwise,}\end{cases}
$$
after `EvenOrthogonal.MatrixModel.Comparison.gram_eval` rewrites the matrix
expression as $B$. By construction $Xv_i=v_{i+1}$, and $v_{2m+1}=0$.

## The frame (`EvenChain.frame`)

For $0\le i<m$ take $u_i=v_i$ and $z_i=((-1)^ic)^{-1}v_{2m-i}$. Since all
indices $i+j$ and $(2m-i)+(2m-j)$ with $i,j<m$ differ from $2m$, the
$u_i$ are mutually orthogonal, and so are the $z_i$; and
$B(u_i,z_j)=\delta_{ij}$. So `evenFrame` provides $g$ in `evenPoints m d`
with $ge_i=u_i$ and $gf_i=z_i$, where $e_i,f_i$ are `EvenFrame.left` and
`EvenFrame.right`.

## The relations

Elements of `evenPoints m d` preserve $B$ (`EvenChain.isometry`). Put
$w=g^{-1}v_m$ and $Y=g^{-1}Xg$. By `EvenFrame.col_left` and
`EvenFrame.col_right` the hyperbolic coordinates of $w$ are $B(w,e_i)$ and
$B(w,f_i)$, that is $B(v_m,u_i)$ and $B(v_m,z_i)$, and these vanish since
$m+i\ne2m$ and $m+2m-i\ne2m$ for $i<m$. Also $B(w,w)=B(v_m,v_m)=(-1)^mc\ne0$.

Since $g$ is invertible, each relation for $Y$ may be checked after applying
$g$, where $gYz=Xgz$. Then $Ye_i=e_{i+1}$ for $i<k$ and $Ye_k=w$ follow from
$Xv_i=v_{i+1}$. Next $Xv_m=v_{m+1}=(-1)^kc\,z_k$, and
$(-1)^kc=-(-1)^mc=-B(w,w)$, which gives $Yw=-B(w,w)f_k$. For $i<k$,
$Xz_{i+1}=((-1)^{i+1}c)^{-1}v_{2m-i}=-z_i$, which gives $Yf_{i+1}=-f_i$.
Finally $Xz_0$ is a multiple of $v_{2m+1}=0$, so $Yf_0=0$.
