# Assembling the frame and moving its base

`pureFrame` proves the [frame assembly assertion](PureFrame.md). We verify the formulas of Mœglin and Waldspurger, vol. 1, I.1.11, p. 17 using the two identifications $e_i$ and $s_i$ of each pure chart.

Apply $e_i$ or $s_i$ to a relative map into component $i$. This cancels the inverse chart. Compatibility with projection and the composition law for the group maps follow at once. The relative cochain becomes $p_j p_i^{-1}$, so its composition law follows from $(p_kp_j^{-1})(p_jp_i^{-1})=p_kp_i^{-1}$. Its local constancy follows from those of $p_i$ and $p_j$. On an arbitrary test scheme, use naturality of $s_i$ to pull this formula back to the test scheme. Applying $e_i$ to the desired inner descent equation then gives the descent equation for $e_j$, since conjugation by $\pi(p_jp_i^{-1})$ followed on the right by conjugation by $\pi(p_i)$ gives conjugation by $\pi(p_j)$.

For any locally constant cochain $c$ on the simply connected cover at $i$, define
\[
 T_i(c)_\sigma=s_i(c_\sigma)p_i(\sigma).
\]
By naturality and inner descent,
\[
 s_i(\sigma x)=p_i(\sigma)\sigma(s_i(x))p_i(\sigma)^{-1}.
\]
Thus applying $s_i$ to the cocycle equation for $c$ and multiplying on the right by $p_i(\sigma)\sigma(p_i(\tau))$ gives exactly the cocycle equation for $T_i(c)$. Every step is reversible. In particular $T_i(u_{ij})=p_j$ proves the cocycle law for $u_{ij}$.

For projected classes the analogous identity for $e_i$ converts a coboundary witness $x$ relating $c,d$ to the witness $e_i(x)$ relating $T_i(c),T_i(d)$. The proof uses surjectivity to write every witness in this form and cancels the factor $\pi(p_i(\sigma))$ to recover the initial equation. Applying the assumed enumeration to $T_i(c)$ therefore gives existence and uniqueness of $j$ for the class of $c$ at $i$. This proves the full K-condition for the constructed frame.
