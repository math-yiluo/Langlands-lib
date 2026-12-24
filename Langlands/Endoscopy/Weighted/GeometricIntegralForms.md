# Integral forms on the cocharacters of a torus

Let $T$ be a commutative group scheme over $F$ split as a torus over $K$. The map `evaluate` sends an integral linear form $l$ on $X_*(T_K)$ to a homomorphism $T(K)\to K^\times$. It satisfies
$$
\operatorname{evaluate}(l)(x(v))=v^{l(x)}.
$$
Here `point` denotes $x(v)$, with $v\in K^\times$. This is the integral evaluation needed for logarithmic cup products. The construction uses the tensor description of torus points from `GroupScheme.TorusPointsTensorGalois` and the contraction used in `LocalDuality.TorusCupDescent`.

The inverse of the tensor equivalence gives a coordinate on which we contract the cocharacter factor against $l$. The formula on pure tensors follows from the inverse identity and integer scalar multiplication. Tensor induction proves `point_induction` and hence `point_ext`, so checking multiplicativity in the form reduces to addition of exponents. The same generators establish `evaluate_action` for the contragredient action and `evaluate_post` for pullback along a morphism of tori. The latter uses functoriality of base change on points. Finally `extend_point` identifies the extension of a generator along $E\to K$ with the generator obtained by extending the unit and the cocharacter. Its proof identifies the two tower maps in the point and lattice descriptions.
