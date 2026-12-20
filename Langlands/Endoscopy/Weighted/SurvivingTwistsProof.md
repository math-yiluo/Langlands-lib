# The rational component index of each surviving twist

`Langlands.Endoscopy.Weighted.survivingTwists` proves
[`SurvivingTwistsStatement`](SurvivingTwists.md). Write $S$ for the
surviving indices, $H=M\cap G^\Gamma$ and $d_\gamma(x)=\gamma(x)^{-1}x$.
For each $i\in S$ the proof computes both $|S|$ and the rational index
at $t_i$ as the order of the same finite group of coinvariants.

## Move to an integral point

Fix $i\in S$ and choose $g\in H$ with $a=g t_i$ and
$\xi=a\eta a^{-1}\in U$. In Lean the latter point is `B.conj a⁻¹ η`.
Left multiplication by $g$ preserves all defects (`fixed_mul`), so
$a$ belongs to the twist locus. Take the supplied `IntegralTwistModel`
at $\xi$. Put $I'=a I a^{-1}$, $N'=a N a^{-1}$ and $J=I'\cap K$.
The model gives a component map $q:I'\to C$ with kernel $N'$ and
Frobenius actions $F$ on geometric points, $\phi$ on $K$ and $\sigma$
on $C$. Write $d=d_F$.

For any $x\in G$,

$$
 d_\gamma(xa)=d_\gamma(a)\, a^{-1} d_\gamma(x) a.
$$

Since $d_\gamma(a)\in I$, this lies in $I$ exactly when
$d_\gamma(x)\in I'$ (`mul_defect_iff`). This identity relates two
families of representatives.

* Given $l\in S$, choose $h\in H$ with $(ht_l)\eta(ht_l)^{-1}\in U$.
  Applying `support` to $ht_l a^{-1}$ gives $ht_l a^{-1}=k b$ with
  $k\in K$ and $b\in N'\subseteq I'$. The identity gives $d(kb)\in I'$.
  Stability implies $d(k)=F(b)d(kb)b^{-1}\in I'$. As $F$ acts on $K$
  by $\phi$, this makes $k$ an integral twist. Writing $b=a e a^{-1}$,
  $e\in I$, gives $ka=ht_l e^{-1}$ (`integral_rep`).
* For an integral twist $y\in K$, the model's `defects` property
  upgrades $d(y)\in I'$ to $d_\gamma(y)\in I'$ for every $\gamma$.
  Thus $ya$ belongs to the original twist locus, where `covers` gives
  $ya=h t_l e$ with $h\in H$ and $e\in I$. Since $I$ centralizes
  $\eta$, the point $(ht_l)\eta(ht_l)^{-1}$ equals $y\xi y^{-1}$,
  which belongs to $U$ by `integral`. Hence $l\in S$ (`surviving_rep`).

## Compare double classes

For integral twists $y,z$, `same_iff` proves

$$
 z\in K^\phi y J \quad\Longleftrightarrow\quad HyaI=HzaI.
$$

The forward direction uses $K^\phi\subseteq H$ and $Ja\subseteq aI$.
For the converse, `DoubleCoset.eq` gives $za=h(ya)e$ with $h\in H$
and $e\in I$. Thus $z=hyb$ for $b=aea^{-1}\in I'$. Even when $b$ is
outside $K$, the map $q$ is defined on $b$ and on $F(b)$. The lemma
`IntegralTwistModel.same_of_geometric` uses

$$
 d(z)=F(b)^{-1}d(y)b,\qquad
 q(d(y))^{-1}q(d(z))=q(b)\sigma(q(b))^{-1}.
$$

The last expression is in the image of $\delta(c)=c\sigma(c)^{-1}$,
the homomorphism `twistChange σ`. The classes in
$C_\sigma=C/\operatorname{im}\delta$ agree, so the first part of
[`integralTwistClasses`](IntegralTwistClassesProof.md) gives the integral
equivalence.

In `count`, choose one integral twist $f(l)$ for each $l\in S$ by
`integral_rep`. Its original double class $Hf(l)aI$ equals $Ht_lI$.
The converse construction and `same_iff` show that the family covers
all integral twists up to integral equivalence. If $f(l)$ and $f(m)$
are equivalent, `same_iff` and separation of the original family give
$l=m$. The second part of `integralTwistClasses` now gives finiteness
of $S$ and a bijection $l\mapsto[q(d(f(l)))]$ from $S$ to $C_\sigma$.

## Compute the rational index

Equivariance gives $q(I'\cap G^\Gamma)\subseteq C^\sigma$. For the
reverse inclusion, `fixed_lift` lifts $c\in C^\sigma$ to $u\in J$ by
`IntegralComponentData.lift`. Then $q(d(u))=\sigma(c)^{-1}c=1$.
The equation for this defect already has a solution $u$ in $K$, so
`IntegralComponentData.lang` supplies $v\in J\cap\ker q$ with
$d(v)=d(u)$. Thus $uv^{-1}$ is $\phi$-fixed, hence $\Gamma$-fixed,
and still has component $c$. This proves `fixed_image`.

The lemma `rational_index` uses `Subgroup.relIndex_ker` and
`Subgroup.index_range` for the endomorphism $\delta$ of the finite group $C$
to obtain

$$
 [I'\cap G^\Gamma:N'\cap G^\Gamma]
 =|q(I'\cap G^\Gamma)|=|\ker\delta|=[C:\operatorname{im}\delta]=|S|.
$$

Finally `change_index` uses `Subgroup.relIndex_comap` and
$\operatorname{im}j=G^\Gamma$ to compute the index at $t_i$ in the
geometric group. Conjugation by $g$ preserves $G^\Gamma$ and carries
the two transported subgroups at $t_i$ to $I'$ and $N'$. This gives
the displayed index for every $i\in S$. If $S$ is empty, finiteness
is immediate and there is no index to compute. The argument uses the
model hypotheses as given, including geometric support.
