# Reversed tensor coefficients in the Jacquet module

For a symmetric word shape $B$ let $C$ be the shape recovered from its
cuts. Thus $B^{\rm rev}=C$. Let $\rho$ be the action on the original
normalized induction, $R$ the reversal of the tensor factors, $S$ the
pinned intertwiner there and $A$ its action at the identity.

`CellMap.coefficient` starts with $q(z)=[\rho(w)z]_C$ for signed reversal
$w$. By `long_lower`, conjugating the lower radical by $w$ gives the upper
radical for $C$. This makes $q$ invariant under the lower radical by the
coinvariant relation, applied through `jacquetModuleEquiv`. Right translation
converts the identity evaluation formula for $S$ to
$(Sz)(\theta x)=A(z(x))$. Together with the subgroup stability from
`CellGeometry` these facts give the hypotheses of `blockRepresentatives`.

Let $L$ be the resulting coefficient map and put $i=L R^{-1}$. Take a
simultaneous representative $z$ for $R^{-1}t$ and put $y=\rho(w)z$.
Then $i(t)=[y]_C$ and $i(R A R^{-1}t)=[Sy]_C$ because $\theta(w)=w$.
For a reversed Levi tuple $m^{\rm rev}$, `reverse_action` moves its action
through $R^{-1}$ by `FiniteTensor.reindexEquiv_apply_action`. The formula
for $L$ supplies $\delta_B^{1/2}(m)$. It cancels the reversed half-modulus
by `leviHalfModulus_reverse`, so `translate_levi` gives
$$
\delta_{B^{\rm rev}}^{1/2}(m^{\rm rev})\,i(X^{\rm rev}(m^{\rm rev})t)
   =[\rho(m^{\rm rev}) y]_C.
$$
Here $X^{\rm rev}$ is the reversed tensor representation, and the Levi
acts on $y$ through its block diagonal. Reindexing the tuple is bijective.

Finally, if $y$ is supported on the open cell then $\rho(w^{-1})y$ is
supported on $P U^-$ by `open_product`. The range assertion of
`blockRepresentatives` therefore supplies $t$ with
$L(t)=q(\rho(w^{-1})y)=[y]_C$. Thus $i(Rt)=[y]_C$.
