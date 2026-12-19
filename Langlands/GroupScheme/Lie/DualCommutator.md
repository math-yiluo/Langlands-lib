# Commutators of tangent vectors in two square-zero directions

Let `G` be an affine group scheme over `Spec R`, let `A` be a commutative `R`-algebra and let `S` be a commutative `R`-algebra with an algebra map `incl : A →ₐ[R] S`. For `s ∈ S` with `s * s = 0`, `dualLift R incl s hs : A[ε] →ₐ[R] S` is the algebra map that is `incl` on `A` and sends `ε` to `s`. Pushing a tangent vector `x ∈ lieKernel G A` (a point of `G(A[ε])` over `1 ∈ G(A)`) forward along it places `x` in the direction `s`, written `x_s`.

The main theorem `commutator_dualLift` says: if `δ`, `ε` and `ε δ` are of square zero in `S`, then for tangent vectors `x`, `z`

`x_δ⁻¹ * z_ε * x_δ * z_ε⁻¹ = ⁅z, x⁆_{ε δ}`

in `G(S)`. The bracket is the Library's Lie bracket on `lieKernel G A`. For example, `S` may be the doubled dual numbers `A[ε][δ]`.

**Proof.** Points of `G` with values in a commutative `R`-algebra `S` are compared through their Hopf coordinates. `hopfConv G x` is the algebra map classifying `x`, viewed in the convolution algebra `WithConv (hopfAlgebra G →ₗ[R] S)`. It is injective (`hopfConv_injective`), sends products to convolution products (`hopfConv_mul`) and `1` to `1` (`hopfConv_one`), and commutes with change of coefficients (`hopfConv_affineMap`). The Hopf coordinates of a tangent vector pushed forward along an algebra map are `1` plus the image of its counit derivation (`hopfConv_affineMap_lieKernel`). For `dualLift` this reads `hopfConv G x_s = 1 + s • D_x` (`hopfConv_dualLift`), where `D_x` is the counit derivation of `x` composed with `incl`.

The convolution formula `kernelCounitDerivationLinearEquiv_lie` for the bracket gives `D_{⁅z,x⁆} = D_z D_x − D_x D_z`. The identity `x_δ * ⁅z, x⁆_{εδ} * z_ε = z_ε * x_δ` then becomes, in Hopf coordinates, the ring identity `one_add_smul_commutator`:

`(1 + δ a)(1 + ε δ (b a − a b))(1 + ε b) = (1 + ε b)(1 + δ a)`.

This identity holds in every algebra over a commutative ring in which `δ² = ε² = 0`. The theorem follows by rearranging in the group `G(S)`.

**Source and provenance.** Milne, *Algebraic Groups*, 2022 corrected reprint, §10d, 10.20–10.22, pp. 192–193, defines the bracket of an algebraic group over a field by `[x, y] = ad(x)(y)`, where `ad` is the differential of the adjoint representation. Expanding that definition with two square-zero parameters gives the commutator formula above. This module does not compare the Library's bracket with `ad`. It derives the formula from the convolution description of the bracket in `Langlands.GroupScheme.Lie.AffineBracket`, over an arbitrary affine base and for arbitrary coefficient algebras.
