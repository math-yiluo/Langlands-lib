# Projectivity of the coefficient quotient

`Langlands.GroupScheme.Loop.latticeCriterion` proves `LatticeCriterionStatement`.
Let $R=A[[t]]$, $D=R^r$, and $d=2N$. Mapping $D$ into Laurent columns by
multiplication by $t^{-N}$ identifies it with the upper bound. The inverse
image $M$ of $L$ under this injection is isomorphic to $L$ and contains
$t^dD$. Composing with the window and the quotient by the truncated image
identifies $Q=D/M$ with that coefficient quotient as an $A$-module.
Surjectivity and the kernel calculation use `Lattice.block_surjective` and
`Lattice.mem_of_block_mem`. In particular $Q$ is finite over $A$.

## From the disc to the coefficient ring

Suppose $M$ is finite projective over $R$. Choose a splitting
$i:M\to R^n$, $p:R^n\to M$ with $pi=1$. Send $x\in D$ to the first $d$
coefficients of $i(t^dx)$. This vanishes on $M$, so defines an $A$-linear
map from $Q$ into $(A^d)^n$. To go back, pad by zeros to obtain power
series, apply $p$, include into $D$, discard the first $d$ coefficients
and take the class in $Q$. Indeed the difference between a power series
column and its padded truncation is $t^d$ times its tail. After applying
$p$ the difference is thus in $t^d M$, so discarding the first $d$
coefficients recovers $x$ modulo $M$. The resulting splitting makes $Q$
projective over $A$.

## From the coefficient ring to the disc

Suppose $Q$ is projective over $A$. Put $F=R\otimes_A Q$, finite projective
over $R$. Consider the sequence

$$0\longrightarrow F\xrightarrow{g}F\xrightarrow{e}Q\longrightarrow 0,$$

where $g(a\otimes q)=ta\otimes q-a\otimes tq$ and $e(a\otimes q)=aq$.
Evaluation is surjective and kills the image of $g$. If $g(z)=0$ then
multiplication by $t$ on $z$ agrees with the endomorphism induced by $t$
on $Q$. Iterating $d$ times gives $t^d z=0$. Flatness of $Q$ over $A$
preserves injectivity of multiplication by $t^d$ on $R$, so $z=0$.
To see exactness in the middle, the proof puts $a\otimes q-1\otimes aq$
in the range of $g$ by induction on an exponent killing $q$. Writing
$a=tb+c$ with $c$ constant reduces the difference to $g(b\otimes q)$ plus
the corresponding difference for $b$ and $tq$. Tensor induction now puts
$z-1\otimes e(z)$ in the range for every $z$.

Finally let $\pi:D\to Q$ be the quotient map. Projectivity gives lifts
$i:D\to F$ and $p:F\to D$ with $ei=\pi$ and $\pi p=e$. On $M$, the map
$i$ factors uniquely through $g$ as $g j$. The map $M\to D\times F$ taking
$x$ to $(x,jx)$ has left inverse $(y,z)\mapsto y-pi(y)+pg(z)$ valued in
$M$. Thus $M$ is finite projective. Transferring to $L$ and applying
`Lattice.HasBounds.full` gives the lattice condition.
