# Analytic translations in all unramified parameters

`HeightData.level` is the Iwasawa height $h(pk)=H(m_P(p))$ for $p\in P$ and $k\in K$. The compact intersection condition makes this well defined. It is right $K$-invariant. For any $x\in G$, the function $k\mapsto h(kx)$ on $K$ is locally constant by openness of $K$, so its range is finite by compactness.

For a flat family $f_s$ of sections of the unramified twists, `eval_level` computes $f_s(x)$ from $f_t(x)$ by multiplication by the unramified character at $s-t$ evaluated on $h(x)$. This follows by decomposing $x=pk$ and using the inducing law. At fixed height this scalar is the exponential of a finite linear combination of the coordinate differences, hence analytic jointly in $s$.

`regularTranslations` partitions the restriction of the translate $k\mapsto f_t(kx)$ according to the finitely many heights. Apply a linear left inverse of compact restriction at $t$ to each part and take flat extensions of the resulting sections. The sum of the parts with the character coefficients is exactly $k\mapsto f_s(kx)$. Moving that section to $t$ via compact restriction and then back to $s$ proves the claimed finite expansion. This argument does not require the individual parts on $K$ to satisfy the inducing law.

This is the full-parameter version of the argument in `UnramifiedAction`, used to specialize the induced actions in the reduction of AGIKMS §§2.1–2.3. It uses the stated compact, open, Iwasawa and height hypotheses and needs no regularity of the intertwining integrals.
