# Cancellation of the fixed centre indices

`FixedCenterIndicesStatement` isolates the subgroup calculation of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3, pp. 164–170, (16)–(20) (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The calculation starts after the two real Jacobians have been identified and the centre product (18) has been established. It ends at (20), before the inversion corrected by *Errata*, §1, p. 1 (`waldspurger-2009-errata-pondere-tordu`, SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`).

## Subgroups for a contributing pair

`FixedCenterDiagram T Tbar` uses any two commutative groups. In the application these are the complex points of the two dual tori on p. 161, $\widehat T$ and $\widehat T_{/\widehat\theta}/Z_{\widehat{\bar G}}$, with `τ` the map $\widehat\tau_{\rm ad}$. Subgroups are written in torus coordinates. Each fixed centre uses the action belonging to its own group, as on pp. 159–161.

* `G`, `M` are the full centres of $\widehat G,\widehat M$. `fixedG`, `fixedM` impose both $\widehat\theta$ and Galois invariance. `thetaTorus` is $(\widehat T^{\widehat\theta})^0$.
* `M'`, `Gs`, `Mε`, `Lε` are the full Galois-fixed dual centres for $M',G[s'],M'_\epsilon,L^\epsilon$. `V`, `T₀`, `U` are the identity components in `M'`, `Mε`, `Lε` respectively.
* `barR`, `barH`, `barL`, `barLs` are the full fixed centres for $\widehat{\bar R}_{\rm ad},\widehat{\bar H},\widehat{\bar L}_{\rm ad},\widehat{\bar L}_{\rm ad}[\bar s']$. In particular `P` pulls back the **full** last subgroup. This follows (17) and (20) and avoids the additional identity component printed on p. 167. For $A=P\cap T_0$ the needed product $A=(P\cap V)U$ follows from (18) and $U\subseteq P$ directly.

The structure asks for the inclusions in its fields, the Levi product `fixedM = fixedG ⊔ V` of p. 166, `Mε = Lε ⊔ T₀` of p. 169 and (18), $T_0=VU$. It also asks for the three intersection identities on p. 168, the two barred centre products of p. 165 and the two image inclusions for $\widehat\tau_{\rm ad}$ from pp. 163 and 166. The barred products read $\bar H=\bar L_s\bar R$ and $\bar R=\bar L\,\tau(V)$ in this subgroup notation. The structure does not construct these relations from reductive groups.

## The assertion

Write $[X:Y]=[X:X\cap Y]$ for `Y.relIndex X`, with value zero at infinite index. Assume $[M':V]$, $[L^\epsilon:U]$, $[\bar L_s:\bar L]$ and $f=[\tau^{-1}(\bar L)\cap\mathrm{fixedM}:\mathrm{fixedG}]$ finite. Here $f$ is `fiberIndex`, the number in (13). For any nonzero real $d$ the two expressions in (16), with the stable determinant factor expanded as on p. 168, are

$$
c_I=d\frac{[\bar H:\bar R]}{[\bar L_s:\bar L]f},\qquad
c_J=\frac{[M':M]}{[G_s:G]}\frac{d}{[L^\epsilon\cap M':G_s]}.
$$

Set $B=L^\epsilon\cap T_0$, $C=G\cap V$ and $k=[U\cap V:U\cap C]^{-1}[C:U\cap C]$. The statement requires finiteness of $[L^\epsilon\cap M':G_s]$ and that $U$ be a common finite-index subgroup of $A,B$. It asserts (17) and (19), $c_I=d[A:U]^{-1} k$ and $c_J=d[B:U]^{-1} k$, together with $c_J\ne0$ and (20), $c_I/c_J=[A:U]^{-1}[B:U]$.

The reason for this generality is that the two calculations reduce by subgroup products and index multiplicativity to the same expression $d[Z\cap V:C]^{-1}$ for $Z=P,L^\epsilon$ respectively. One may then compare the two index towers through $C$ and $U\cap V$ starting at $U\cap C$ inside $Z\cap V$. This file states the calculation and does not prove it or address the geometric hypotheses.
