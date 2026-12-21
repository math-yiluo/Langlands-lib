# Right self-adjunction of the dual of the connected Aubert action

Let $G$ be a connected reductive group over a nonarchimedean local field with a maximal split torus, a generic cocharacter and an order of the simple relative roots. On the category $\mathcal C$ of finite-length smooth complex representations of its rational points, let $D$ be `rationalAubertAction`, and let $V$ denote the smooth contragredient. Put $H=V\circ D^{\mathrm{op}}$, so that $H(X)= (D X)^\vee$.

`rationalAubertDualAdjunction` supplies an adjunction $H^{\mathrm{rightOp}}\dashv H$. Equivalently there are natural bijections
$$
\operatorname{Hom}_G(Y,(D X)^\vee)\simeq\operatorname{Hom}_G(X,(D Y)^\vee).
$$
`rationalAubertAdjunction` states the existence of this adjunction.

The construction `finiteLengthDualAdjunction` dualizes comparison isomorphisms on the summands of a category decomposition. The smooth dual is additive by evaluation on vectors. Each summand of a finite-length object has finite length by the retract property, so orthogonality on components gives the vanishing required by `blockAdjunction`. The rational specialization uses the decomposition by association classes of standard Levis, the natural comparison with sharp, and the terminal adjunction and orthogonality results with size equal to the cardinality of the representative subset.

This adjunction is an intermediate result for the comparison of induction functors in AGIKMS, Appendix B, Theorem B.2.3(5). It concerns the entire finite-length category, including nonsplit extensions.
