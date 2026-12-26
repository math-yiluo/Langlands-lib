# A common Tate comparison for two product coordinates

`ProductShearStatement` isolates a change of coordinates in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §7.4.2, printed p. 117. There the
action is integrated after forming the Künneth product. The statement here
is a derived formulation for any two cartesian presentations
$(p,q)$ and $(p,m)$ of $Z=G\times_S X$. For a group acting on $X$,
$m$ is the action and $q$ the projection.

Use separated schemes of finite type over a field of positive characteristic
different from $\ell$ and the bounded constructible category with
$\overline{\mathbf Q}_\ell$ coefficients. Write $g:G\to S$, $f:X\to S$,
$T_W=\mathbf1_W(d)[2d]$, $H=g_!T_G$ and $A=f_!\mathbf1_X$. Assume $g$
smooth of relative dimension $d$. For $r:p^*T_G\simeq T_Z$, let $K_q(r)$
and $K_m(r)$ denote the relative Künneth maps, with codomains identified by
the composition isomorphism $b:f_!q_!T_Z\simeq f_!m_!T_Z$.

`IsProductShear` specifies the unique automorphism $e$ of $H\otimes A$
satisfying
\[
  K_m(r)\circ e=b\circ K_q(r)
\]
for every $r$. It suffices to verify this identity for a single $r$.
Indeed, replacing $r$ by $s$ changes both Künneth maps by the compact
image of the same automorphism $s\circ r^{-1}$ of $T_Z$.

`IsShearCap` specifies the unique map $H\otimes A\to A$ obtained by
applying $e$ and then integrating $H$ by the smooth trace of $g$. For
any $r$ preserving the trace in the $(p,m)$ square, the condition on this
map is equivalent to equality with
$f_!(\operatorname{Tr}_m)\circ b\circ K_q(r)$.
The assertion concerns a common comparison throughout. It leaves open
whether the trace normalizations for the two squares agree.
