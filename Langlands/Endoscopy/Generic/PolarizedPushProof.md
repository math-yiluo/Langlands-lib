# Polarization of the compact twist

`polarizedPush` proves `PolarizedPushStatement`. It constructs the pairing
needed by `splitPhase`, using the fiber equality to prove injectivity.

Write $q_g=ag\theta(ag)^{-1}$, $Q_g=q_g q_1^{-1}$ and $x_g=aga^{-1}$.
The axis condition gives $\eta_C(q_1)=1$, so $w(g)=\eta_C(Q_g)^{-1}$
is the required phase even when $a$ is not fixed by $\theta$. Expanding
$Q_g=ag\theta(g)^{-1}a^{-1}$ gives

$$U(g,h)=Q_{gh}Q_g^{-1}Q_h^{-1}=[x_g,Q_h].$$

Then $w(gh)=b(g,h)w(g)w(h)$ for $b(g,h)=\eta_C(U(g,h))^{-1}$.
The defect $U(gh,j)U(g,j)^{-1}U(h,j)^{-1}$ is the double commutator
$[x_g,[x_h,Q_j]]$ in $K_C$. Its character is trivial, proving
multiplicativity of $b$ in the first variable. Expanding $w((gh)j)$ and
$w(g(hj))$ gives multiplicativity in the second variable.

For $m(h,z)=ah\iota(z)(ah)^{-1}$, the assumed inclusions put $m(h,z)q_h$
in $K_C$. By `compactFiber` these products exhaust $K_C$. Applying this
to $kq_1$ writes any $k\in K_C$ as $m(h,z)Q_h$. Conjugating by $x_g$
gives $m(gh,z)U(g,h)Q_h$. Both $m$ factors have the same character
$\eta_c(z)$, so if $b(g,-)=1$ then $x_g$ intertwines $C$. The
intertwining hypothesis forces $p_1(g)=1$.

Finally, the axis condition on $w$ makes $b$ trivial on pairs lifting the
same axis. Using surjectivity of $p$, choose $u_r\in J$ with
$p(u_r)=(r,1)$ and $v_s\in J$ with $p(v_s)=(1,s)$. Then $b(g,h)$ depends
only on $p_1(g)$ when $p_1(h)=1$, and only on $p_2(h)$ when $p_2(g)=1$.
Hence $\chi(r)(s)=b(u_r,v_s)$ is multiplicative in both variables. If
$\chi(r)=1$, then $b(u_r,-)=1$ and the preceding argument gives $r=1$.
Factoring $g$ as $(gv_{p_2(g)}^{-1})v_{p_2(g)}$ gives
$w(g)=\chi(p_1(g))(p_2(g))$. This supplies the phase and injectivity in
`splitPhase`, which yields the test and its integral.
