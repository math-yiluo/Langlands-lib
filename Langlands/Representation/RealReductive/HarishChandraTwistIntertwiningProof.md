# Proof of the Harish-Chandra intertwining identities

The compact identity follows by evaluating the ambient intertwining equation at
the image of a compact element. The two actions on the subtype agree with the
ambient action by `IsHarishChandraModuleOf`.

For a real Lie algebra element `X`, apply the continuous map to the difference
quotients along `exp(t D₀ X)`. The exponential identity identifies this curve
with the twist of `exp(t X)`. Intertwining identifies the resulting quotients
with those of the image vector along `exp(t X)`. Uniqueness of the limit gives
the Lie action identity on `1 ⊗ X`. Complex linearity and tensor induction
extend it to the complexified Lie algebra.
