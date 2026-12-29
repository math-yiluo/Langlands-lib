# A common scalar for periodic translations

Arthur, *A stable trace formula III*, §5, pp. 62–65, uses a connected tempered component parametrized by a compact torus modulo a finite group, and fixes a height to handle central translates of orbital integrals. The following elementary argument gives a sufficient condition for the common central scalar in the orbital comparison. Its application is to the action of a single central element of height zero. The proof is independent of the representation theory used to construct the component.

## Statement

Let $T$ be a preconnected topological group, $E$ a complex vector space and $\varphi_t$ a family of linear forms indexed by $T$. Suppose for each $f\in E$ the function $t\mapsto\varphi_t(f)$ is a finite linear combination of continuous circle characters (`IsCharacterSum`). Let $r:E\to E$ be a map for which each $f$ has a positive period, so that $r^n(f)=f$ for some $n>0$ depending on $f$. Suppose for each $t$ some $c_t\in\mathbb C$ satisfies $\varphi_t(r(f))=c_t\varphi_t(f)$ for all $f$. Then `common_scalar_of_periodic` gives **one** $c$ that works for every $t$ and $f$. This concerns the action on the forms, so the scalar specified at a zero form need not be unique.

## Proof

First a character sum $p$ vanishing on a nonempty open $U$ vanishes everywhere. Induct on the number of terms and select one character $\chi_j$. For $x_0\in U$ and $g$ with $gx_0\in U$, the difference
\[
 p(gx)-\chi_j(g)p(x)
\]
vanishes on $U\cap g^{-1}U$. Its expression has one fewer term. Induction makes the difference zero everywhere. Thus the subgroup of $g$ for which this difference is identically zero contains a neighborhood of the identity. It is open and closed, hence all of $T$. Translating the value at $x_0$ gives the result. Continuity now implies that finitely many character sums, each nonzero somewhere, can be made simultaneously nonzero in any prescribed nonempty open set.

If all forms vanish, take $c=0$. Otherwise choose $f$ such that $\varphi_t(f)$ is nonzero on a nonempty open set, and take a positive period $n$ for $f$. On this set iteration gives $c_t^n=1$. If no scalar works globally, for each of the finitely many $n$th roots $c$ of unity choose a test $g_c$ on which the scalar law fails somewhere. Apply simultaneous nonvanishing to the character sums for $r(g_c)-c g_c$ on the open set above. At the resulting point, the sum indexed by $c=c_t$ must be zero, a contradiction.
