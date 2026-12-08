# Normalized holomorphy for a mixed-size real pair

`RealMixedPair.blocks` realizes a real character and a size-two real standard block as actual smooth singleton inducing blocks. The Boolean selector gives their two source orders. The normalization uses the pair factors of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.1. [Original article](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0.pdf#page=3)

`RealMixedPair.normalizedHolomorphicAt` assumes unnormalized presentation existence and positive weight for the size-two block. It gives a regular normalized presentation wherever the shifted relative exponent has nonnegative real part, in either source order.

The proof identifies the actual induced space with the standard model at each spectral parameter and compares the flat compact inputs. At each fixed target Levi coordinate times a compact element, a triangular and compact decomposition recovers the full scalar coefficient from the reduced compact coefficient. The resulting triangular character, flat weight and epsilon factor are entire in the parameters. The complex Gamma recurrence supplies the coarse pair ratio, and compact chart continuation produces a normalized presentation whose reduced denominator is nonzero at the point.
