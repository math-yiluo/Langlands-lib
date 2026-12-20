# Transporting a section along the line of twists

`Langlands.Endoscopy.GenericIntertwining.flatInduction` proves `FlatInductionStatement`. Write $m:P\to M$ for the Levi projection and $b=a\circ m$.

## Height on the compact model

The subgroup $L$ of elements of $P$ lying in $K$ is compact because $P$ is closed and $K$ is compact. The continuous function $b$ attains its maximum on $L$ at some $p_0$. For $q\in L$,

$$b(p_0)+b(q)=b(p_0q)\leq b(p_0).$$

Thus $b(q)\leq 0$. Applying the same argument to $q^{-1}$ gives $b(q)=0$. For any two decompositions $g=pk=q\ell$ in $PK$ we have $q^{-1}p=\ell k^{-1}\in L$, so $b(p)=b(q)$. The lemma `exists_height` chooses one decomposition for each $g$ and proves that the resulting function $t:G\to\mathbb R$ satisfies $t(pk)=b(p)$ for every decomposition.

## Extension through an arbitrary section

Given a section $f$ at $z$, `Parabolic.exists_flat_of_line` defines

$$F_s(x)=\exp((s-z)t(x))f(x).$$

The identity $t(px)=b(p)+t(x)$ makes the scalar change the inducing action from $\pi_z$ to $\pi_s$. The half modulus is the same in both actions. Also $t(xk)=t(x)$ for $k\in K$. If $H$ is an open subgroup fixing $f$ by right translation, $H\cap K$ fixes each $F_s$. Thus `Induction.smoothFunctionOf` constructs the required normalized induced sections. Since $t$ vanishes on $K$, the restriction is independent of $s$. At $s=z$ the scalar is one everywhere.

## Admissibility and the translated family

The compact representatives $K$ make $P\backslash G$ compact by `Induction.compactSpace_leftQuotient_of_compact_representatives`. The lemma `Parabolic.ind_admissible_of_compact_cover` applies `Aubert.General.smoothInduced_inducingRepresentation_isAdmissible` with the given continuous projection and the original smooth representation.

The inverse Levi equivalence of $w$ is a continuous group isomorphism. Pullback preserves admissibility by `isAdmissible_comp_continuousMulEquiv`, and the translated line has continuous additive exponent $a\circ w^{-1}$ on the Levi. Applying the two constructions again gives admissibility at zero and flat extensions through every section on the translated side.
