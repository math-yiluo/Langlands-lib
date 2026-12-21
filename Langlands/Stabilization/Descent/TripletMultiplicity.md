# The two multiplicities of a triplet in geometric descent

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VI.6.5, pp. 709–710, compare the multiplicities of a conjugacy class of
triplets $(G',M',\widehat M)$ in sums (1) and (2). After applying VI.6.2,
the numerical identity required is (4). `TripletMultiplicityStatement`
expresses the index computation in that comparison.

Take two twisted matrix L-groups over the same group $W$ and endoscopic
data `D` and `E` for them. Write $P$ and $B$ for `D.dual` and `D.aut`,
and $Z$ for `fixedG L`. Transport the second ambient dual group, the
second endoscopic dual group, its automorphism group, and the second fixed
centre by an injective homomorphism of matrix groups. Write the images as
$M,H,A,U$, respectively. Thus `barredAutOrder` for the two data has the
meaning $b_D=[B:PZ]$ and $b_E=[A:HU]$.

The variables $N,T$ represent the preimage of the fixed relative Weyl
group in the normalizer of $M$, and the stabilizer of the triplet. The
calculation takes as hypotheses

* $M\le N\le N_{\mathrm{GL}}(M)$ and $T\le N\cap B\cap N_{\mathrm{GL}}(H)$,
* $T\cap M\le A$ and $H\le T\cap P$,
* $Z\le T\cap U$, $Z\cap P\le H$ and $U\cap T\le HZ$.

In particular the last central inclusion, for which MW use the induced
torus on p. 710, is an input. The statement does not construct the
triplets or identify the orbits in the geometric sums. It starts with the
resulting stabilizer indices. Set

$$
w=[N:M],\qquad w'=[T\cap P:H],\qquad d=[T:HZ],
$$
$$
n_1=[B:TP],\qquad n_2=[N:TM]\,[A:(T\cap M)U].
$$

Products of subgroups in these displays are written as joins in Lean.
The hypotheses $b_D,b_E,w,w'\ne 0$ impose finite index, since
`Subgroup.relIndex` uses zero for an infinite index. The conclusion gives
$n_1,n_2,d\ne 0$, the intermediate identities
$n_1d=b_Dw'$ and $n_2d=wb_E$, and hence the cross product form of (4),

$$w n_1 b_E = w' n_2 b_D.$$
