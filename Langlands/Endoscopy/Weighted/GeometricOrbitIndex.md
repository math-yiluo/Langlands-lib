# Ordinary indices and the geometric obstruction

Consider a family of indexed local orbits and a geometric quotient of its restricted centralizer. Suppose the local endomorphisms of the quotient presentation agree with the coefficient automorphisms of the indexed orbits. Write $\sigma$ for adelic Frobenius, $P$ for the principal subgroup, $\partial t=t/\sigma(t)$, and $d$ for the obstruction in the coinvariants of the geometric component group, written additively.

`readIndex` identifies the local coinvariants with the prescribed ordinary index group $Y_i$. It uses equality of the boundary images and the given local index isomorphism. `indexClass` is the homomorphism $f_i$ from $Y_i$ to the target of $d$ obtained by reading this identification backwards and applying the local geometric class. Its value on the index of a local element $a$ is $d$ of the adele supported at $i$ with entry $a$.

For a restricted tuple $c$ of orbit labels, let $v_i$ be its ordinary values and $p_c$ its tuple of twists after choice of integral representatives. The signed index formula for translated representatives gives $-v_i$ for the index of the local twist. Thus its component contribution is $-f_i(v_i)$. The geometric matching criterion gives, for any finite set $Z$ outside which $v_i=0$,
$$
 p_c/(\sigma j)^{-1}\in P\,\mathrm{im}(\partial)
 \quad\Longleftrightarrow\quad \sum_{i\in Z} f_i(v_i)=d(j).
$$
Indeed the negative sign in the local calculation cancels the sign from inverse Frobenius twist. `geometric_solvable` also proves the version with existentially quantified $Z$, since the components of a restricted tuple vanish cofinitely and `readIndex` preserves zero.

For local lists obtained by cycling through geometric branches, `indexClass_first` evaluates the homomorphism on an ordinary class by inserting its representative on the first branch only. The product defining the cycle comparison then has just one potentially nonidentity factor. All the formulas are consequences of the indexed orbit conventions and the geometric quotient presentation.
