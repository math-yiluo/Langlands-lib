# The root characters on Cartan exponentials

Let `R` satisfy `R.IsConnectedRealPoints` and let `𝔥` be a θ-stable
Cartan subalgebra. For `Y ∈ 𝔥 ∩ ⁰𝔤`, its exponential lies in the
Cartan subgroup `R.cartanSubgroup 𝔥` of `⁰G`.
`cartanRootCharacter_cartanZeroExp` evaluates the root character there.
On the root space, the adjoint action is multiplication by `exp(α(Y))`.
The complex dimension of that space is one, so this scalar equals the
determinant.

To compute the action, the proof writes each complex root vector as
`1 ⊗ U + i ⊗ V`. After applying a complex linear functional, the real
adjoint differential equation for `U` and `V` gives the scalar equation
`f′ = α(Y) f`. The derivative of `exp(−t α(Y)) f(t)` vanishes, and
testing all linear functionals recovers the action on the vector.

For a positive system `P` satisfying `R.IsCartanPositiveSystem 𝔥 P`,
taking the product over `P` gives `exp(2ρ(Y))` for the square character.
Thus `rhoCoverExp` lifts the exponential from `𝔥 ∩ ⁰𝔤` to the ρ-cover
attached to `P` by pairing it with `exp(ρ(Y))`. The lift is continuous
and carries addition to multiplication.
