# Assembling restricted products of symmetric tests

The passage from local to global compatible families in Arthur, *The Endoscopic Classification of Representations*, §3.4, pp. 150–151, (3.4.11), uses products of local tests with prescribed unramified factors. See also Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, v5, §4.3, p. 95. `HeckeAssemblyStatement` is a derived closure result for forming those products in a single symmetric adelic Hecke space. It retains the joint infinite factor.

Assume the one-place, level and spanning statements specified in the Lean declaration. The levels are compatible with the given finite compact open subgroup and cover compact sets outside finitely many places. The centre and twist respect separation at every finite place. `SeparatedInfinity` requires that combining the joint infinite component of one central element with the finite component of another gives a central element in the specified subgroup, and that the twist commutes with the same operation on arbitrary points.

Suppose there is a symmetric test nonzero at the identity. There is then a finite set $V$ of finite places such that for **every** finite $S\supseteq V$, every joint infinite test $u$ in the span of symmetric slices and every family of local tests $v_p$ in the corresponding spans, the function
$$
 x\longmapsto u(x_\infty)\prod_{p\in S} v_p(x_p)\,b^S(x)
$$
belongs to the symmetric Hecke space. Here $b^S$ is `outsideValue` of `RestrictedHecke`, with the inverse central character and no volume factor. The exceptional set can be chosen before the factors. This permits factors to be selected by local matching after fixing $S$.
