# Artin weights from classical blocks

`PadicBlockWeightsStatement` is a p-adic reduction of the weight calculation in AGIKMS v3, Appendix A.6, Lemma A.6.1, for the application to §1.7, Proposition 1.7.2. The archimedean case is separate. The reduction uses `ArthurNormalization.BlockPairs`, hence concerns the mixed and signed square blocks over the base field.

Let $w$ be a lift of $-1$ in the bottom Weil subgroup, and let $\beta=\chi-\chi'$ be a nonzero restricted coroot for two restricted standard weights. Write $s$ for `ClassicalPinned.lines L β`, the positive absolute coroots restricting to $\beta$. Fix a torus evaluation $\tau$. At $(w^{-1},1)$ suppose that the standard parameter for $\chi$ has indexed diagonal $\tau(a)$ on a finite set $A$ of lattice vectors.

* When $\chi'\ne-\chi$, require a corresponding diagonal on $B$ for the second parameter. `DifferenceLabels` means that the map $(a,b)\mapsto a-b$ gives a bijection from $A\times B$ to $s$.
* When $\chi'=-\chi$, `SquareLabels` requires the sums $a+b$ for $a,b\in A$ to enumerate $s$ up to interchange, permitting equal terms only for the symmetric square. The uniqueness hypothesis on sums applies to all pairs in $A$, including equal terms.

Under these hypotheses the Weil action at $w$ on the pair at $\beta$ has an upper triangular basis with diagonal $\tau(\alpha)$ indexed by $\alpha\in s$. The label conditions and the standard diagonals are inputs. For an application with a trivial pinned action this computes the Levi part itself.
