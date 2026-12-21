# Aligning two integral twisted points: the proof

`unramifiedTwistAlignment` proves
[`UnramifiedTwistAlignmentStatement`](UnramifiedTwistAlignment.md).
Write $\eta$ for the base point `T.base`, $\Gamma$ for
$\operatorname{Gal}(F^{\rm sep}/F)$, $K$ for `unramifiedUnit M`, $N$ for
`T.N` and $I$ for `T.I`. Let $y$ lie in the twist locus of $I$ and suppose
$\eta$ and $y\eta y^{-1}$ (`B.conj y⁻¹ T.base`) are integral. The proof
first collects the inputs at $\eta$. It then applies a purely
group-theoretic lemma, `UnramifiedTwistAlignment.align`.

## The inputs at the base point

The identity lies in the twist locus. So
[`transportedTwist`](TransportedTwistProof.md) applies at $y=1$, where
the transported point is $\eta$ itself (`conj_inv_one`). It gives an
automorphism $\delta$ of $G$ with $\delta^m=1$ that acts on geometric
points as $\tau$, the adjoint action of $\eta$. Since $\eta$ is integral,
$\delta$ extends to an automorphism of the model $M$. It also gives a
connected fixed group $j:H\to G$ of $\delta$, which is a closed subgroup
with $H$ connected reductive. Its image on geometric points is the image
of $N$ under conjugation by $1$, that is $N$ itself. Hence
$I=Z(G(F^{\rm sep}))^\tau N$. The proof uses $\delta$ and $H$ throughout
in place of the automorphism and the neutral group carried by `T`. It
never compares two automorphisms of $G$ that agree on geometric points.

With $\delta$, $m$ and $H$:

- [`integralFixed`](IntegralFixedProof.md) gives a reductive model $L$ of
  $H$ and a closed immersion of $L$ into $M$ over $j$.
- [`geometricFixedCoset`](GeometricFixedCosetProof.md) gives
  `unramifiedUnit L` $=j^{-1}(K)$. It also gives the factorization
  $x=j(d)k$ with $k\in K$ whenever $x^{-1}\tau(x)\in K$.
- [`unramifiedUnitLang`](UnramifiedUnitLangProof.md) gives one Galois
  element $s$. The image of $M(\mathcal O)$ lies in $K$. Each point of $K$
  has a positive $s$-period, and every Galois conjugate of it lies in $K$
  and equals $s^n$ of it for some $n\ge 0$. The equation
  $s(b)^{-1}b=a$ is solvable in $K$, and in `unramifiedUnit L`, exactly
  when the reversed products of $a$ have a period (`PeriodicDefect`).
- [`twistCentralLifts`](TwistCentralLiftsProof.md) gives, for each
  $a\in I$, a point $z\in Z(G(F^{\rm sep}))^\tau$ with $z^{-1}a\in N$ and
  $z^r=1$ for some positive $r$ prime to the residue characteristic.
  [`unramifiedCentralTorsion`](UnramifiedCentralTorsionProof.md) puts this
  $z$ in $K$.

`equivariant` records that $j$ and $\tau$ commute with the Galois action
(naturality of coefficient extension). `injective` records that $j$ is
injective on geometric points because it is a closed subgroup. By
`IsConnectedFixed.comp_eq`, $j\circ\delta=j$, so $\tau$ fixes $N$
pointwise.

`conj_eq_left` computes conjugation in the left coordinate at $\eta$:
$B.\mathrm{conj}\,x\,\eta=(x^{-1}\tau(x))\cdot\eta$. Consequently
`conj_mem` says that $B.\mathrm{conj}\,x\,\eta\in K\eta$ if and only if
$x^{-1}\tau(x)\in K$. Write $\eta=g_0\cdot o$ and $y\eta y^{-1}=g_1\cdot o$,
where $o$ is the origin and $g_0,g_1$ are images of points of $M(\mathcal O)$.
Then $y\eta y^{-1}=(g_1g_0^{-1})\cdot\eta$ with $g_1g_0^{-1}\in K$, so
`conj_mem` at $x=y^{-1}$ gives $y\,\tau(y^{-1})\in K$.

## The group-theoretic alignment

`align` works with arbitrary groups $\Gamma$, $G$ and $D$, with $\Gamma$
acting on $G$ and $D$. Its data are an injective equivariant $j:D\to G$, an
equivariant endomorphism $\tau$ of $G$, an element $s$ and a subgroup $K$.
It assumes the period, orbit and Lang properties above, the coset
factorization, and central lifts in $K$ of finite order. For $y$ with all
Galois defects in $I=Z(G)^\tau\,j(D)$ and $y\,\tau(y^{-1})\in K$, it
produces $d\in j(D)$ with $yd\in K$ and all Galois defects of $yd$ in
$Z(G)^\tau$. The steps are:

1. The factorization at $y^{-1}$ gives $y^{-1}=j(d_0)k_0$ with $k_0\in K$.
   Put $t=k_0^{-1}=y\,j(d_0)\in K$.
2. The defect $c=s(t)^{-1}t$ lies in $K$. It also lies in $I$, because
   $c=j(s d_0)^{-1}\,\bigl(s(y)^{-1}y\bigr)\,j(d_0)$.
3. A central lift gives $z\in Z(G)^\tau\cap K$ with $z^r=1$ and
   $a=z^{-1}c\in j(D)\cap K$.
4. The defect $c$ is periodic because $t\in K$ solves its Lang equation.
   The central point $z$ is periodic by `periodic_center`: from an $s$-period
   $n$ of $z$ and $z^r=1$, the reversed product over $nr$ terms is
   $P_n^r=1$. For central $z$, `iterate_central_mul` shows that the
   reversed products of $za$ are those of $z$ times those of $a$, and that
   the former are central. At the common period $n_1n_2$
   (`iterate_mul_eq_one`), the products for $c$ and for $z$ are trivial, so
   the product for $a=z^{-1}c$ is trivial too (`periodic_inv_mul`).
5. Write $a=j(a')$ with $a'\in j^{-1}(K)$. Since $j$ is equivariant and
   injective, it intertwines the iterations defining the reversed products,
   and `periodic_of_map` pulls the period back to $a'$. The Lang criterion
   on $j^{-1}(K)$ gives $b'$ with $s(b')^{-1}b'=a'$. Put $b=j(b')\in K$.
6. Put $k=tb^{-1}=y\,d$ with $d=j(d_0)\,b^{-1}\in j(D)$. Then $k\in K$, and
   because $z$ is central,
   $$
   s(k)^{-1}k=s(b)\,c\,b^{-1}=s(b)\,z\,s(b)^{-1}b\,b^{-1}=z .
   $$
7. For any $t\in\Gamma$, $t(k)=s^n(k)$ for some $n\ge 0$. The fixed center
   is Galois stable (`smul_mem_center`, `smul_mem_twistCenter`). If
   $d_i=s^i(k)^{-1}k$, then $d_{i+1}=s(d_i)\,d_1$, so `pow_defect_mem`
   puts every $d_n$ in $Z(G)^\tau$.

## Assembly

The lemma `align` is applied to the point map of $j:H\to G$, to $\tau$,
to $s$ and to $K$, with the inputs above. It returns
$d\in j(H(F^{\rm sep}))=N$ such that $k=yd$ lies in $K$ and all Galois
defects of $k$ lie in `twistCenter τ`, which is `twistCenter` of the
adjoint action of $\eta$. Finally $k^{-1}=d^{-1}y^{-1}$, and
`TwistedSpace.conj_mul` gives
$B.\mathrm{conj}\,k^{-1}\eta=B.\mathrm{conj}\,y^{-1}(B.\mathrm{conj}\,d^{-1}\eta)$.
Since $\tau$ fixes $d^{-1}\in N$, `conj_eq_left` gives
$B.\mathrm{conj}\,d^{-1}\eta=\eta$. So $k$ carries $\eta$ to the same
point as $y$.

The main theorem sets `maxHeartbeats` to 800000. The Galois action on
geometric points elaborated in this file carries the monoid structure
`Hom.monoid` of the points. The action inside `twistLocus` in the
statement carries the monoid structure obtained from the group
structure. The two are definitionally equal, but checking this is costly.
