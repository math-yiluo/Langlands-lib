# Vanishing at the zero section for Kummer twists

Work with bounded constructible $\overline{\mathbf Q}_\ell$-complexes on
separated schemes of finite type over a finite field $k$ of characteristic
different from $\ell$. Let $q:Y\to\mathbf A^1_k$ be smooth. Pull back
$J:\mathbf G_m\hookrightarrow\mathbf A^1$ along $q$ to form $j:U\to Y$
with second projection $b:U\to\mathbf G_m$. Let $A$ be dualizable
on an open $W$ containing the complement of $j(U)$.

For a positive integer $n$ with a primitive $n$th root of unity in $k$
and a nontrivial character $\chi$ of $\mathbf Z/n$, write $L$ for the
associated Kummer line. For any $i:V\to Y$ with image disjoint from
$j(U)$, `zeroPullKummerStar` proves

$$
i^* Rj_*(j^* A\otimes b^* L) = 0.
$$

The proof factors $i$ through $w:W\hookrightarrow Y$ by `liftOverOpen`.
For any complex $B$ on $\mathbf G_m$, `localTensor` identifies the
restriction to $W$ of $Rj_*(j^*A\otimes b^*B)$ with
$w^*A\otimes(qw)^*RJ_*B$. First `smoothBaseChangeIso` restricts the
direct image to $W$. There $w^*A$ is dualizable by hypothesis,
so `dualizableProjection` applies the projection formula. Smooth base change
along $qw$ gives the second factor.

For $B=L$, the [arithmetic Kummer comparison](../../Correspondence/Laumon/ArithmeticKummerClean.md)
identifies $RJ_*L$ with the extension by zero $J_!L$. The map $qi$
misses the image of $J$ by the pullback square. Thus `zeroPullExtension`
kills the second factor after restriction to $V$, giving the asserted
vanishing. This is the boundary calculation used in
[compact pushforward on the punctured line](CleanLinePush.md).
