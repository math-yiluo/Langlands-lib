# Tame coefficient levels with a fixed hyperspecial factor

The full torsion coefficient system of the Harris tower is constructed using the congruence kernels of the coefficient action at a place ℓ. At a different prime p with a prescribed hyperspecial factor, the embedded p-factor has identity component at ℓ. It therefore fixes the full ℓ-power coefficient module at every exponent and belongs to every coefficient level.

`cmHarrisTameCoefficientLevel` projects the actual full coefficient level to the tame group. It is a small tame sublevel of the original tame level. Since the full coefficient level contains the entire hyperspecial factor, taking the product recovers exactly the full level, as shown by `cmHarrisTameCoefficientLevel_product`. Normality of the full kernel gives normality of the tame level. Thus the original coefficient cover has an integral level map whenever the prime-local tame maps are represented.
