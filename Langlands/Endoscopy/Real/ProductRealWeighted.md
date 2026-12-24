# Recovering a weighted sum of oriented characters

Let $f$ assign a complex weight to each equivalence class in `OrientedClasses`. The functions `weightedCharacter` and `weightedNumerator` use finite sums over these classes. We assume `IsConnectedRealPoints`, a connected compact Cartan with positive system, a Haar measure on the norm-one group, a frame with linearly independent forms and an orthogonal section matching a discrete real sum. `finite_orientedClasses` deduces finiteness from the nonzero product in `card_orientedClasses_mul_of_connectedCartan`.

Write $b_C$ for `classNumerator` of the class $C$. Linearity and `classNumerator_spec` show that the Fourier coefficients of the weighted character multiplied by the Weyl denominator on the regular cover are

$$
b_f=\sum_C f(C)b_C.
$$

If $\tau$ belongs to the support of $C$, then $b_C(\tau)\ne 0$. Every other class contributes zero there. Indeed, a nonzero contribution implies a shared occurrence, hence equality of supports by `IsOrientedSupport.eq_of_mem` and equality of classes by `classSupport_injective_of_connectedCartan`. Thus `weightedNumerator_ne_iff` identifies the support of $b_f$ with the union of supports of the classes having nonzero weight. In particular `recover_weight` gives

$$
f(C)=b_f(\tau)/b_C(\tau).
$$

Each class has such a frequency. Uniqueness of finite Fourier coefficients on the regular cover now proves `weightedCharacter_eq_iff`. Two weighted sums agree there exactly when all class weights agree. This applies to arbitrary complex weights, including the constant weight one.
