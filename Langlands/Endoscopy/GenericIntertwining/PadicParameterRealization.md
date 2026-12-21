# Weight parameters and the split central character over a p-adic field

`PadicParameterRealizationStatement` isolates a step in the p-adic case of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2, Appendix A.6, Lemma A.6.1, pp. 151–156. The real and complex cases are separate. The step relates the adjoint weight representations used in the epsilon factors to the action of the lift defect on the inducing space.

Fix a common closure over $F$, an intermediate field $E$, and an additive character of $E$. First choose `PadicClassical.Constants` over these fields, including normalized reciprocity, its epsilon system, a self-dual measure, geometric Frobenius and a Weil lift $w$ of $-1$. The rest of the assertion applies uniformly for this choice.

Supply a signed Levi $L$, a weight path $P$, a splitting $S$ (with trivial diagram action in the split case), a continuous Weil–Deligne pair $A$, and `ClassicalMatrix.Model` at $w$. This model records the adjoint matrix realization and opposite-weight pairing, the pinned action, root-line bases on returning weights and triangular coordinates with torus value $\tau$. Supply also a frame realizing $L$ on an actual Levi $D.M$ and an irreducible complex representation $\pi$ of that Levi.

`GLBlocks.Occurs` requires one nonzero vector in `GLBlocks.generators` per nonzero signed block. The scalar matrix $-I$ must map to the indicated block value at $-1$ in the frame. The GL representation and its parameter must match under a full correspondence on a p-adic field of the same residual characteristic. The parameter at a lift of $-1$ has coordinates for the block or its negative relative to $\tau$. This test needs only the indicated GL occurrences. Identifying the fields, embeddings and parameters for a particular Levi, and supplying the adjoint model, remain hypotheses of the application.

For every weight $\beta$ the matrix fibre is stable. There is a `PadicClassical.Parameter` with exactly the subpairs on these fibres, the restrictions of the model's diagram action, the given splitting and the given torus value. For every split central cocharacter $y$ and every vector $v$ it satisfies
$$
\pi(y(-1))v = \tau(y) v.
$$
The assertion does not require temperedness for this step. It does not assert existence of a classical correspondence or of the operator cocycle.
