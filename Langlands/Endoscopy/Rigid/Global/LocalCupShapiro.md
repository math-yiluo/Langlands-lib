# Comparing the global roots with the local splitting

This is the Shapiro calculation for Kaletha, *Global rigid inner forms*
(2018), §3.3, Corollary 3.3.8. Use the notation of `LocalCupRoots`.
For $s=p(\sigma)$ and $x=q\dot u$ we need the entry of the Tate
cocycle at $(s,s^{-1}q,x)$.

In the Shapiro representative `TateSection.two`, the local idèle at $u$
is translated by the chosen representative of $qj_u(D_u)$.
`readIdele_support` shows that its coordinate at the selected lift of $v$
can differ from one only for $u=v$ and $q\in j_v(D_v)$. In that case
write $q=j_v(d)$. Restricting the induced cocycle to the identity coset
recovers the original one. Hence the coordinate is
$L_v(\bar\sigma,\bar\sigma^{-1}d)$, where $L_v$ is `localUnit` and
$\bar\sigma\in D_v$. This is `shapiro_entry`, expressed with `spread`
and `fundamentalMaps`.

For each $u$, `TateTower.entries_shapiro` supplies a cochain relating the
actual entries of $T$ to the induced ones. Choose $B(a,x)$ to be an
$n$th root of its image under $\pi$, and put $C(q,u)=B(q,q\dot u)$.
The adjustment is
$$
 J_\sigma(q,u)=B(s,x)\frac{\sigma C(s^{-1}q,u)}{C(q,u)}.
$$
Reading the comparison identity at the specified arguments gives
$A_\sigma^n=J_\sigma^n\operatorname{spread}(\mathrm{fundamentalMaps}(L_v,\sigma))$
for the cochain $A$ of `LocalCupRoots`. The cochain $J$ is locally
constant since $p$ is locally constant and only finitely many units occur
in $C$. In $\partial J$ all the $C$ factors cancel. What remains is
$\sigma B(p(\tau),s^{-1}x)B(s,x)/B(p(\sigma\tau),x)$.

Finally extend the local splitting $\alpha$ by one, obtaining `onFibre`.
This operation commutes with powers. The action of $s$ preserves the
chosen fibre and its complement. Thus if the local differential is
$f$ times a constant $a$, the differential of `onFibre` is the product
of `spread` applied to $f$ and to the constant map with value $a$. The
second factor is constant on each $qj_u(D_u)$ by subgroup membership.
