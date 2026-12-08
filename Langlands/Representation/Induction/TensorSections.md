# Finite sums of tensor products of covariant functions

The module `Langlands.Representation.Induction.TensorSections` proves a purely algebraic
expansion lemma for functions on a finite product of groups with values in a tensor product.

Let `ι` be a finite index set and, for each `v : ι`, let `G v` be a group with subgroups `P v`
and `J v` such that the double coset space `P v \ G v / J v` is finite, and let
`σ v : Representation 𝕜 (P v) (X v)` be a representation of `P v` on a vector space `X v` over
a field `𝕜`. Let `Y` be a further vector space over `𝕜`. The main theorem,
`Langlands.Induction.TensorSections.exists_sum_tprod_sections`, says: a function

`Ψ : (∀ v, G v) → (⨂[𝕜] v, X v) ⊗[𝕜] Y`

that is covariant in each variable separately,

`Ψ (Function.update y v (p * y v)) = (slot v (σ v p)).rTensor Y (Ψ y)` for `p ∈ P v`,

and right invariant in each variable separately,

`Ψ (Function.update y v (y v * j)) = Ψ y` for `j ∈ J v`,

is a finite sum

`Ψ y = ∑ k, (⨂ₜ v, f k v (y v)) ⊗ₜ q k`

where every `f k v : G v → X v` is covariant, `f k v (p * x) = σ v p (f k v x)` for `p ∈ P v`,
and right invariant under `J v`, and `q k ∈ Y`. Here `slot v a` is the endomorphism of
`⨂[𝕜] w, X w` acting by `a` on the factor `v` and by the identity on the other factors; it is
computed on pure tensors by `slot_tprod` and is homogeneous in `a`, `slot v (c • a) = c • slot v a`
(`slot_smul`).

No topology enters: the theorem is applied with `G v` a locally compact group, `J v` a compact
open subgroup fixing `Ψ` on the right, and `X v` a space on which `σ v` is smooth, but the
statement needs only the finiteness of the double coset spaces.

## Proof

1. *Simultaneous covariance and invariance* (`map_covariant`, `map_right_invariant`). By
   induction over finite subsets of `ι`, the covariance in each variable gives
   `Ψ (fun v => p v * y v) = (PiTensorProduct.map fun v => σ v (p v)).rTensor Y (Ψ y)`, and the
   right invariance in each variable gives `Ψ (fun v => y v * j v) = Ψ y` when every `j v`
   lies in `J v`.
2. *Fixed vectors at double coset representatives.* Fix representatives `r v` of a double coset
   `P v r v J v` at every `v`. If `q ∈ P v` and `(r v)⁻¹ q (r v) ∈ J v`, then
   `q * r v = r v * ((r v)⁻¹ q (r v))`, so the right invariance in the variable `v` shows that
   `Ψ r` is fixed by the factor-`v` action of `σ v q`.
3. *Fixed vectors in tensor products* (`exists_sum_tprod_tmul_of_slot_fixed`). If a vector
   `u ∈ (⨂ v, X v) ⊗ Y` is fixed, on each factor `v`, by a set `𝓕 v` of endomorphisms, then `u`
   is a finite sum of products of pure tensors whose factor at `v` is fixed by `𝓕 v`. For each
   `v` let `π v` be a projection of `X v` onto the subspace fixed by `𝓕 v` (a left inverse of the
   inclusion). Moving the factor `v` to the front (`splitAt`, through
   `PiTensorProduct.equivPiTensorComplSingletonTensor`) and taking coordinates in a basis of the
   complementary tensor factor (`TensorProduct.equivFinsuppOfBasisRight`), the coordinates of
   `u` are fixed vectors, so `u` is fixed by the factor-`v` action of `π v`
   (`rTensor_slot_eq_self`). By induction over the factors (`mapOn`, `rTensor_mapOn_eq_self`),
   `u` is fixed by `⨂ v, π v`; applying it to an expansion of `u` in pure tensors
   (`exists_sum_tprod_tmul`) gives the claim.
4. *Sections on one double coset* (`doubleCosetSection`). For a representative `r` and a vector
   `w ∈ X` fixed by `σ q` whenever `r⁻¹ q r ∈ J`, the function equal to `σ p w` at `p r j` and to
   `0` off `P r J` is well defined, covariant and right invariant under `J`
   (`doubleCosetSection_apply`, `doubleCosetSection_mul_left`, `doubleCosetSection_mul_right`,
   `doubleCosetSection_eq_zero`).
5. *Assembly.* For each tuple `x` of double cosets, expand `Ψ` at the tuple of representatives
   by step 3 with `𝓕 v = {σ v q | (r v)⁻¹ q (r v) ∈ J v}` and replace each factor by its double
   coset section from step 4. At a point `y`, only the tuple `x` of double cosets of the
   components of `y` contributes, since a pure tensor with a zero factor vanishes; writing
   `y v = p v * r v * j v` and using steps 1 and 2 identifies the remaining sum with `Ψ y`.

## Provenance

The module is derived and internal; it states no external theorem. It is the algebraic core of
the expansion of a global induced section, restricted to finitely many places, in local induced
sections. In the Library it is applied, in
`Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSection`, to produce simultaneous
source sections at finitely many finite places for the local intertwining integrals of
F. Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*,
Amer. J. Math. 106 (1984), 67–111, (0.1), p. 72. Such an expansion is the input to the
description of a global intertwining operator through the finite product of local operators in
C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4)
22 (1989), 605–674, §II.1 (pp. 643–644) and the paragraph before Lemma III.1 (p. 650).
