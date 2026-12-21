# A right self-adjunction from transposition

Let $F$ be an endofunctor on smooth complex representations. Suppose we can transpose forms $FA\to B^\vee$ into forms $FB\to A^\vee$ involutively, and precomposing by $F(a)$ corresponds to postcomposing by $a^\vee$. Involutivity supplies the other naturality law. Reversing the variables of the invariant forms on both sides then gives natural equivalences

$$\operatorname{Hom}(B,(FA)^\vee) \simeq \operatorname{Hom}(A,(FB)^\vee).$$

`adjunctionOfTranspose` builds the adjunction $H^{\mathrm{rightOp}}\dashv H$ for $H(A)=(FA)^\vee$ by these Hom equivalences, where $H$ has the opposite category as its domain. Reversing a form uses the canonical bidual map, which need not be an isomorphism.

`Complex.terminalAdjunction` specializes this construction to the terminal quotient in any degree of the normalized complex in AGIKMS, Appendix B, §§B.1–2. The hypotheses are compactness of the parabolic coset spaces and integral induction duality over the whole group for every term. To verify naturality, pull the forms back through the natural terminal projection. The degree map takes an individual summand into the corresponding summand. Its map on orbit sections acts on the input vector and leaves the clopen set unchanged. This gives the required equality by uniqueness of the transposed form. This adjunction is a derived tool for Theorem B.2.3(5), pp. 158–159.
