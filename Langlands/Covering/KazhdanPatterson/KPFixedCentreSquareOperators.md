# Realizing square tests by traces of adjoint products

`IsKPSquareOperatorFamily` concerns a group $G$ acting unitarily and topologically irreducibly on each complex Hilbert space $H_i$. Each member has a nonzero complex linear map $A_i$ from a common test module to the bounded operators on $H_i$. Every left translate of a test must be realizable simultaneously on all members, and all bounded intertwiners of the actions must intertwine the test operators. The products $A_i(t)^*A_i(t)$ are required to be trace class.

`IsKPSquareOperatorFamily.squareSystem` proves that
$$q_i(t)=\operatorname{tr}(A_i(t)^* A_i(t))$$
forms an `IsKPSquareSystem`. This abstracts the Hilbert basis construction in `ArchimedeanUnitaryCharacterSeparationReduction` for use with operators on covers. The group is arbitrary. No integration formula or continuity of the group action is used.

With a Hilbert basis $b_{ik}$ of $H_i$, the basis trace formula gives the summable series of squared column norms $\sum_k\|A_i(t)b_{ik}\|^2=q_i(t)$. These columns form a linear map to the Hilbert sum. If the map vanished, applying the operator to each vector's basis expansion would give zero for every test, contradicting nonvanishing. The translation law passes directly to columns.

For a nonzero bounded intertwiner $B:H_i\to H_j$, its adjoint intertwines in the reverse direction. By the unitary commutant theorem $B^*B$ and $BB^*$ are scalars. Associativity of $BB^*B$ and the norm identity for $B^*B$ show the two scalars are the same nonzero number. Applying the test intertwining law to both $B$ and $B^*$ shows that $B$ intertwines the adjoint products too. Cyclicity of the trace with $B,B^*$ gives equality of the two square traces after cancellation of the scalar.
