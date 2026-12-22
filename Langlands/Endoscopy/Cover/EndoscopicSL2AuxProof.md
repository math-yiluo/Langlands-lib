# Recovering the auxiliary embedding from the matrix extension

`Langlands.Endoscopy.Cover.EndoscopicSL2.auxiliary` proves
`AuxiliaryStatement` using the convention of Kaletha, *Covers of reductive
groups and functoriality*, §4.5, proof of Proposition 4.5.1, p. 67, for
$r_1$ and the inverse parameter of $\mu_1$. The
[statement](EndoscopicSL2Aux.md) specifies the two geometric coordinates.

For $(g,w)$ in the endoscopic group, membership expresses $g n(w)^{-1}$
as $\operatorname{torus}(z)=\operatorname{diag}(z,1,z^{-1})$. Its first
diagonal entry determines $z$ uniquely, and the private function `coord`
chooses it. The stabilizer $U$ is open (`weilStabilizer_isOpen`), so $n$
is continuous (`continuous_weylHom`). The first and last diagonal entries
are $z$ and $z^{-1}$, so $z$ depends continuously on $(g,w)$ as a unit.
The Weyl element conjugates torus elements to their inverses
(`weyl_conj_torus`). Hence the two coordinates $(z,z^{-1})$ satisfy the
multiplication rule for the permutation action on the induced dual. The
cocycle equation for $r_1$ preserves this rule on multiplying the pair by
$r_1(w)$. This gives the continuous homomorphism
$(g,w)\mapsto((z,z^{-1})r_1(w),w)$.

If two elements have the same image, the second coordinates give the same
$w$. Cancelling $r_1(w)$ in the first coordinates then gives the same $z$,
and hence the same $g$. Every group element has this decomposition, so any
homomorphism with the coordinate formula equals the constructed one. On the
stabilizer the action is trivial. Consequently the inverse first
coordinate of the cocycle is a continuous character, and the conjugating
factors $a$ and $a^{-1}$ cancel. The constant unit cocycle satisfies all
the required identities.
