# The last step of the calculation of (10.13) for one Levi subgroup: proof

The module `Langlands.Stabilization.Geometric.LeviEllipticTermsProof` proves

```lean
theorem leviEndoscopicRegrouping : LeviEndoscopicRegroupingStatement.{u,v,w,r}
```

the statement of `Langlands.Stabilization.Geometric.LeviEllipticTerms`. It is the final
calculation on pp. 140–141 of J. Arthur, *A stable trace formula I. General expansions* (2002),
for one Levi subgroup `M` (written `G` in the Lean statement):

`Σ_{M' ∈ 𝓔_ell(M,V)} ι(M,M') Σ_{δ'_S} b^{M̃'}_ell(δ'_S) r^G_M(δ'_S, f) = Σ_γ (Σ_{k ∈ K^{V,E}_ell(M,S)} a^{M,E}_ell(γk) r^G_M(k)) f_M(γ)`.

All further declarations of the module are private.

## Notation

Write `R = J.leviEndoscopicValue rM g`, so that `R(δℓ) = r^G_M(ℓ) g^E(δ)` and `R` vanishes at an
element of the extended endoscopic basis for `S` that is not a product. Write `ρ(γ, k) = rM k · g(γ)`
for `γ` in the invariant basis for `V`, where `g(γ) = DV.invariant γ g`.

## The linear forms

* `pairForm` is the linear form `c ↦ Σ_{γ,k} c(γk) ρ(γ,k)` on finitely supported coefficient vectors
  `c` on the invariant basis for `S`. The sum is finite because `γ × k ↦ γk` is injective
  (`Indexed.product_injective`).
* `DistributionBasis.coordAt D p` sends a distribution in the part `p` to its coordinates in the
  full invariant basis (`(D.A p).repr` followed by `Sigma.mk p`). It sends `B p d` to the transfer
  row `D.transfer ⟨p, d⟩`.
* `partForm p = pairForm ∘ coordAt p`.

## Steps

1. *Transfer of the extended basis.* `DistributionBasis.endoscopic_eq` expands
   `f^E(δ) = Σ_γ Δ(δ,γ) f_G(γ)` from `B = Σ_γ A.repr(B)(γ) A(γ)`. With the product law
   `Δ(δℓ, γk) = Δ(δ,γ) Δ(ℓ,k)` this gives `pairForm (Δ(δℓ, ·)) = r^G_M(ℓ) g^E(δ)`
   (`pairForm_transfer_product`). An element `δ'` that is not a product has zero transfer
   coefficients at the products, so `pairForm (Δ(δ', ·)) = 0`. In both cases
   `pairForm (Δ(δ', ·)) = R(δ')` (`pairForm_transfer`), and so `partForm p (B p d) = R⟨p, d⟩`.
2. *The distribution of (7.3).* In each part `p` let `endoVector p` be the distribution whose
   coordinates are the endoscopic elliptic coefficients, so `C.aEndEll ⟨p, γ⟩` is its coordinate at
   `γ`. By the definition of `CoefficientFamilies.endoscopicCoordinates` it equals the proper sum
   `Σ_z c(z) w(z) B(z)` over the lower fibre `z` in `p`, with lower elliptic coefficient `c(z)` and
   weight `w(z)`, plus `B.repr.symm (b_p)` for quasisplit `M`, where `b_p` are the residual
   coordinates (`endoVector_eq`). Linearity and step 1 give
   `partForm p (endoVector p) = Σ_z c(z) w(z) R⟨p, z⟩ + [M quasisplit] Σ_d b_p(d) R⟨p, d⟩`
   (`partForm_endoVector`, `partForm_properSum`, `partForm_reprSymm`).
3. *Supports.* From `C.EllipticInputs`: a nonzero `C.bEll` lies in `C.ΔEell`, through an elliptic
   invariant coefficient and a nonzero inverse row, or through a lower elliptic pair (`bEll_mem`).
   A nonzero `C.aEndEll` lies in `C.ΓEell` (`aEndEll_mem`).
4. *Finitely many parts.* The three finiteness hypotheses give a finite set `Q` of parts
   containing the part of every product `γk` with a nonzero term on the right, the part of the
   image of every pair with a nonzero proper term, and, for quasisplit `M`, the part of every
   `δ` with `b_ell(δ) R(δ) ≠ 0`.
5. *Right side.* By step 3, the restriction to `k ∈ K^{V,E}_ell(M,S)` can be dropped. Summing the
   resulting double sum over pairs, it equals `pairForm (Σ_{p ∈ Q} coordAt p (endoVector p))`,
   since this vector agrees with `C.aEndEll` on the parts in `Q` and the terms outside `Q`
   vanish. By linearity it equals `Σ_{p ∈ Q} partForm p (endoVector p)` (`rhs_eq`).
6. *Proper part of the left side.* A pair of a datum outside `𝓔_ell(M,V)` contributes `0` by the
   Proposition 8.1 hypothesis, so the restriction to `unram` can be dropped. A pair with a nonzero
   term has an image, so it lies in the image of the injection `Σ_p Fibre p → Pair`, and
   regrouping by parts (`finsum_eq_sum_parts`) gives `Σ_{p ∈ Q} Σ_z c(z) w(z) R⟨p, z⟩`
   (`proper_eq`).
7. *Quasisplit part of the left side.* If `δ ∉ Δ` has `b_ell(δ) R(δ) ≠ 0`, then `δ ∈ C.ΔEell` by
   step 3. Some term `r^G_M(ℓ) g^E(δ₀)` of `R(δ)` with `δ₀ℓ = δ` is nonzero, so `δ` is admissible by
   the largeness hypothesis. Then Global Theorem 1(b) forces `b_ell(δ) = 0`, which is
   impossible. So the restriction to `Δ` can be dropped, and regrouping by parts gives
   `Σ_{p ∈ Q} Σ_d b_p(d) R⟨p, d⟩` (`qs_eq`).
8. Adding steps 6 and 7 and comparing with steps 2 and 5 part by part proves the identity
   (`regroup`).

`finsum_eq_sum_parts` is the general regrouping: a finitely supported sum over a type `X`,
supported in the image of an injection of a sigma type `Σ i, Y i`, equals the sum over a finite
set of indices `i` of the sums over `Y i`, provided the set contains the index of every nonzero
term.
