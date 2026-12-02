# The symmetric quotient for a Rosati action

For a module `V` over a commutative ring `K`, let `ρ a` be a linear operator on `V` for each `a` in a type equipped with `star`. The quotient `RosatiSymmetric.Cotangent ρ` of `V ⊗[K] V` imposes the relations

\[
x\otimes y=y\otimes x,\qquad
\rho(a)x\otimes y=x\otimes\rho(a^*)y.
\]

`homEquivForms` sends a linear map from the quotient to a coefficient module `I` to its evaluation on pure tensors. Bilinearity gives the map on the tensor product in the other direction. Symmetry and the adjoint identities make this map vanish on the spanning relations, so it descends to the quotient. Both inverse identities are checked on pure tensors. Postcomposition with any linear coefficient map `I →ₗ[K] J` commutes with the equivalence, as proved by `homEquivForms_natural` and `homEquivForms_symm_natural`.

The relations come from Lan’s PEL deformation calculation. In (2.2.4.11), the polarization identifies the two cotangent factors. After this identification, the symmetry relation becomes the first relation above. Rosati compatibility transports the dual endomorphism to the action of the involuted element, giving the second relation. Corollary 2.2.4.12 uses the resulting symmetric quotient under the name `Sym_ϱ`. The tensor-product argument works for arbitrary coefficient modules and requires only the indexed linear operators used in the relations.

Source: K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Harvard PhD thesis, 2008 edition revised 14 March 2021, Corollaries 2.2.4.10 and 2.2.4.12, equation (2.2.4.11), printed pp. 159–160 (PDF pp. 187–188). Literature ID `lan-2008-pel-thesis-revision-2021`, SHA-256 `a7a454f5d0735f4bf11f00a8afc14c361c5fc2cefd691d7466f7620ab4c3a079`.
