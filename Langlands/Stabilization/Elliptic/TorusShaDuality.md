# Duality of the localization kernels of tori

`TorusShaDualityStatement` is the named global torus duality input from Kottwitz, *Stable trace formula: cuspidal tempered terms* (1984), (3.4.4.1) and (3.4.5.1), p. 622. It retains the pointed bijections and their naturality for a morphism $p:T\to D$ of tori. Compare (4.2.3)–(4.2.4), p. 623, in the torus case.

For a torus $S$ over a number field $F$, the left side of

$$\ker^1(F,S)\simeq\operatorname{Hom}(\ker^1(F,\widehat S),\mathbb C^\times)$$

is `NumberFieldHasseKernel`, defined by locally trivial cocycles on the algebraic closure cover modulo cohomology. On the right, `Coefficient.kerOne` uses continuous Galois cohomology of the discrete complex dual points. The module states finiteness of the two dual localization kernels and uses `AddChar` for complex characters of an additive group. This gives bijections $u$ for $T$ and $v$ for $D$, sending the trivial class to the trivial character. The normalization needed here is simultaneous adjointness

$$v(p_* a)(b)=u(a)(\widehat p_* b).$$

This condition is unchanged by simultaneous inversion. The statement does not single out a unique pairing or use a group law on the left side.

`TorusLattice` is the geometric cocharacter lattice. The target lattice may be expressed through an equivariant integral isomorphism $e:M\to X_*(D)$. The map $f$ of dual modules is required to send $\chi$ to $x\mapsto\chi(e^{-1}(p_* x))$ on all geometric cocharacters. In the formula, $\widehat p_* b$ denotes a class $c$ in the localization kernel for $T$ with underlying class `coeffMap f 1` applied to that of $b$. The open kernels of the actions on cocharacters supply smoothness for these cohomology groups. These coordinates allow the adjointness identity to be applied directly to a torus quotient described by its cocharacters.
