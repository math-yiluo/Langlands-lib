# Comparing the fixed centre indices in twisted descent

`Langlands.Endoscopy.Weighted.fixedCenterIndices` proves
[`FixedCenterIndicesStatement`](FixedCenterIndices.md) for any two commutative groups.
The calculation comes from J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§6.3, pp. 164–170, (16)–(20) (`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The geometric input consists of the relations in `FixedCenterDiagram` and the identification
of the two real Jacobians with the same $d$. The proof works entirely with subgroups.

Write $[X:Y]=[X:X\cap Y]$ for `Y.relIndex X`, equal to zero at infinite index.
Products of subgroups denote joins. For $Z=P,L^\epsilon$ put

$$
i_Z=[Z\cap V:C],\qquad j_Z=[Z\cap T_0:U].
$$

The proof first computes products of natural numbers, so the identities hold even before
finiteness has been established.

## The barred coefficient

Put $Q=\tau^{-1}(\bar L)$ and $P=\tau^{-1}(\bar L_s)$. We have
$C=G\cap V\subseteq G\cap M'\subseteq\mathrm{fixedG}$, hence
$C=\mathrm{fixedG}\cap V$. Since $\mathrm{fixedG}\subseteq Q$, the modular law gives
$Q\cap\mathrm{fixedM}=\mathrm{fixedG}\,(Q\cap V)$. Thus `fiber_eq` identifies the
fibre size $f$ with $[Q\cap V:C]$.

The tower through $\bar R\cap\bar L_s$ in $\bar L_s$ gives

$$
[\bar L_s:\bar L]=[\bar R\cap\bar L_s:\bar L]\,[\bar H:\bar R],
$$

using $\bar H=\bar L_s\bar R$. Since $\bar R=\bar L\,\tau(V)$ and
$\bar L\subseteq\bar L_s$, the first factor equals $[\tau(V)\cap\bar L_s:\bar L]$.
The numerator subgroup is $\tau(P\cap V)$, so `Subgroup.relIndex_comap` turns this
factor into $[P\cap V:Q\cap V]$. Multiplying by $f$ completes the tower from $C$
to $P\cap V$. This proves `barred_product`,

$$
i_P[\bar H:\bar R]=[\bar L_s:\bar L]f.
$$

## The epsilon coefficient

Let $N=G\cap M'=G\cap G_s$ and $E=L^\epsilon\cap M'$. Then
$C\subseteq N\subseteq G_s\subseteq E$. Since $V\subseteq M\cap M'$, the first two
intersection identities with `thetaTorus` and the modular law give
$M\cap M'=NV$ from $\mathrm{fixedM}=\mathrm{fixedG}\,V$. Also
$M'_\epsilon=L^\epsilon T_0=L^\epsilon V$, so $M'=VE$ by intersection with $M'$.
Consequently

$$
M\cap E=N(L^\epsilon\cap V),\qquad [E:M]=[M':M].
$$

`epsilon_product` computes $[E:N]$ through $G_s$ and through $M\cap E$.
The first step in the second tower has index $[L^\epsilon\cap V:C]$ because
$N\cap V=C$ and $C\subseteq L^\epsilon$. The two towers therefore yield

$$
[G_s:G][E:G_s]=i_{L^\epsilon}[M':M].
$$

## Common factors and finiteness

Both $P$ and $L^\epsilon$ contain $U$ and $C$. By (18), $T_0=VU$, so
$Z\cap T_0=(Z\cap V)U$ and $j_Z=[Z\cap V:U\cap V]$. This uses the full
pullback $P$ of (17) and (20) throughout, avoiding the extra identity component
on p. 167. Put $s=[C:U\cap C]$ and $t=[U\cap V:U\cap C]$.
Computing $[Z\cap V:U\cap C]$ through $C$ and through $U\cap V$ gives
$si_Z=tj_Z$ in `index_towers`.

Finiteness of $[L^\epsilon:U]$ gives $s,j_{L^\epsilon}\ne 0$. The barred product
and the assumptions on $[\bar L_s:\bar L]$ and $f$ give $i_P,[\bar H:\bar R]\ne 0$.
The tower identity for $P$ now gives $t,j_P\ne 0$, and the identity for $L^\epsilon$
gives $i_{L^\epsilon}\ne 0$. Since $V\subseteq M$, finiteness of $[M':V]$ implies
$[M':M]\ne 0$. The epsilon product then forces $[E:G_s]\ne 0$.

In the real coefficients, the barred product cancels $[\bar H:\bar R]$ and the
epsilon product cancels $[M':M]$. Using `factor_eq` to write
$i_Z^{-1}=j_Z^{-1}t^{-1}s$ gives (17) and (19),

$$
c_I=d[A:U]^{-1}t^{-1}s,\qquad c_J=d[B:U]^{-1}t^{-1}s.
$$

For $d\ne 0$ the second coefficient is nonzero. Cancelling $d$ and the common
factor $t^{-1}s$ gives (20), $c_I/c_J=[A:U]^{-1}[B:U]$.
