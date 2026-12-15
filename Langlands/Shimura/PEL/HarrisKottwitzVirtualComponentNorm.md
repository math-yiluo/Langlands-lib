# Norms over a chosen component of a subfield

Let $L\subset M$ be fields of characteristic zero with $M/L$ finite, and fix embeddings $\iota:J\to F$ and $\alpha:L\to F$. The map `componentMap` sends $a\otimes m$ in $J\otimes_{\mathbf Q}M$ to $\iota(a)\otimes m$ in $F\otimes_{L,\alpha}M$. The determinant of multiplication there defines `componentNorm`. This construction isolates the determinant on one embedding of the imaginary quadratic subfield in the virtual comparison.

`componentNorm_map` follows by naturality of the determinant norm under extension of coefficients. `componentNorm_left` absorbs a change on the first tensor factor into $\iota$ by tensor induction. For $F$ algebraically closed, `componentNorm_eq_prod` splits the tensor algebra by evaluation at all extensions of $\alpha$ and uses the diagonal formula for the norm of a product algebra. Each factor is `tensorValue`, evaluation of both tensor factors in $F$.

If an automorphism $c$ of $M$ restricts to $d$ on $L$, precomposing the embeddings by $c$ bijects the extensions of $\alpha$ with those of $\alpha\circ d$. Injectivity follows from surjectivity of $c$, and both sets have cardinality $[M:L]$. Reindexing the product and descending from an algebraic closure proves `componentNorm_right`.
