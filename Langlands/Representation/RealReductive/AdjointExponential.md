# The adjoint action of an exponential

`continuousAd X` is the continuous endomorphism of the finite-dimensional real Lie algebra with value `[X, Y]` at `Y`. The theorem `adjoint_exp_apply` identifies `Ad(exp X)` with the exponential of that endomorphism.

The proof differentiates `exp(tX) Y exp(-tX)` in the ambient associative algebra and transfers the derivative to the Lie algebra by a linear projection. Applying `exp(-t ad X)` to this curve gives a derivative of zero, so the resulting curve is constant. Its values at zero and one give the identity.

The identity follows from the linear adjoint action and its differential as in Wallach, *Real Reductive Groups I* (1988), §2.1.1, printed p. 42, and §2.1.9, printed p. 47.
