# Block determinant twists of metaplectic tensor products

The character `coveredLeviBlockRealPowerCharacter` takes a Levi element
to the product of the specified real powers of the determinant norms of
its blocks. The kernel is open because it contains the intersection of the
open kernels of the individual characters. The coefficient subgroup lies
in the kernel. A common exponent on every block gives the restriction of
the corresponding ambient character by the block determinant identity.

`IsGenuineMetaplecticTensorProduct.blockRealPowerTwist` twists the inducing
representation, the block factors, and the prescribed ambient central
character. A twist preserves irreducibility. The same linear map witnesses
the tensor product after twisting. This follows by lifting an element of
the determinant-power Levi to a tuple in the block covers and applying
the multilinear tensor product formula for the scalar twists of the
block actions.

The determinant twists and the determinant-power central product use
Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Representation Theory 27 (2023), §§4.1–4.2.
[Journal article](https://doi.org/10.1090/ert/659)
