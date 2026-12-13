# Proof of the embedding in the fraction-mod-ring dual

`torsionEmbedding` proves `TorsionEmbeddingStatement`. Let $K$ be the fraction field of the PID $R$. For $d\ne 0$, let $v$ be the class of $1/d$ in $K/R$. The annihilator of $v$ is $(d)$, since $r/d$ lies in the image of $R$ exactly when $r=xd$ for some $x\in R$. Thus $x\mapsto xv$ descends to a map $g$ on $R/(d)$. Since $dg=0$, a second descent gives $r\mapsto rg$ on that quotient. Evaluation at the class of $1$ detects the kernel by the annihilator calculation.

Mathlib's `Module.equiv_directSum_of_isTorsion` supplies a finite decomposition with denominators that are powers of irreducibles, hence nonzero. `DirectSum.linearEquivFunOnFintype` gives coordinates in the product. Sum the cyclic pairings applied to the two coordinate projections at each index. Testing the resulting functional on vectors supported at a single index shows that a kernel element has every coordinate zero.

This is an elementary module argument for the length bound used with the duality coefficients of Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III, §5.2, p. 155.
