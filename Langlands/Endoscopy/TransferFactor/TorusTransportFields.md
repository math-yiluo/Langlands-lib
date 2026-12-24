# Transport of tori: the conjugation `T → T'`

Module `Langlands.Endoscopy.TransferFactor.TorusTransportFields`.

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), proof of
Theorem 3.7.A (pp. 28–29). Suppose two maximal tori `T` and `T'` of `G` contain conjugates of
the same strongly regular element. Then conjugation by a suitable `x ∈ G(F̄)` carries `T` onto
`T'`, and the resulting isomorphism `T ≅ T'` is defined over `F`. The same holds on the simply
connected cover and, on the endoscopic side, for two maximal tori of `H` through the same point
`γ_H`. This module builds these three isomorphisms from centralizer conditions. The descent
itself is `exists_iso_of_conj` and `exists_iso_comp_eq_of_le` in
`Langlands.Endoscopy.TransferFactor.TorusConjugationDescent`.

Throughout, `F` is a field and `K` an `F`-algebra field. For the isomorphisms, `K` is a
separable closure of `F` (`IsSepClosure F K`). `T(K)` is `affinePoints T.toGrp (CommAlgCat.of F K)`.
`i` on points is `affinePointsTarget`, and `GaloisPoint.extend` and `GaloisPoint.conjugate` are
the inclusion of `F`-points and the Galois action on `K`-points.

## Conjugation of the tori

- `exists_conj_eq_of_centralizer`: let `y γ y⁻¹ = i(γ_T)` and `y' γ y'⁻¹ = i'(γ_{T'})` in `G(K)`,
  and suppose the centralizer of `i(γ_T)` in `G(K)` lies in `i(T(K))`. Then with
  `x = y' y⁻¹`, every `i'(p)` with `p ∈ T'(K)` equals `x i(q) x⁻¹` for some `q ∈ T(K)`.
  Proof: `i'(p)` commutes with `i'(γ_{T'}) = x i(γ_T) x⁻¹`, so `x⁻¹ i'(p) x` centralizes
  `i(γ_T)`.
- `conj_inv_conjugate_mem_range`: in the same situation over `F`, let `γ ∈ G(F)`,
  `γ_T ∈ T(F)` and `γ_{T'} ∈ T'(F)`, with both centralizer conditions. Then `x⁻¹ σ(x)` lies in
  `i(T(K))` for every `σ ∈ Aut(K/F)`. Proof: applying `σ` to `y γ y⁻¹ = i(γ_T)` shows that
  `σ(y) y⁻¹` centralizes `i(γ_T)`, so `σ(y) = i(r) y`. Likewise `σ(y') = i'(r') y'`, and
  `i'(r') = x i(q) x⁻¹` by `exists_conj_eq_of_centralizer`. Then `x⁻¹ σ(x) = i(q r⁻¹)`.
- `exists_torusIso_of_centralizer`: if moreover `G` is affine and smooth and `i`, `i'` are
  maximal tori (`IsMaximalTorus`), there is an isomorphism `φ : T ≅ T'` over `F` with
  `i'(φ(t)) = x i(t) x⁻¹` for every `t ∈ T(K)`. This is `exists_iso_of_conj` applied to the two
  lemmas above.

## The simply connected cover

`exists_scTorusIso_of_conj`. Let `a₀` be a choice of simply connected cover `G_sc → G`
(`AlgebraicFundamentalGroup.Choice`), `i`, `i'` maximal tori, and `T_sc`, `T'_sc` their
preimages (`(choiceWithTorus a₀ i hi).scTorus`). Let `x ∈ G_sc(K)` have image `x̄ ∈ G(K)`
(`coverPoints`). Suppose `i'(T'(K)) ⊆ x̄ i(T(K)) x̄⁻¹` and `x̄⁻¹ σ(x̄) ∈ i(T(K))` for every
`σ ∈ Aut(K/F)`. Then there is an isomorphism `φ_sc : T_sc ≅ T'_sc` over `F` acting on
`K`-points as conjugation by `x`. Proof: `exists_iso_of_conj` for the inclusions of `T_sc` and
`T'_sc` into `G_sc`, which are maximal tori. Both hypotheses descend from `G` to `G_sc` because
`T_sc(K)` is the preimage of `T(K)` in `G_sc(K)` (`exists_scTorusPoints_eq`,
`scTorusPoints_square`).

## The endoscopic side

`exists_torusHIso_of_centralizer`. Let `i_H : T_H → H` and `i'_H : T'_H → H` be maximal tori of
an affine smooth group `H` over `F`, with `K` a separable closure of `F`. Let `δ ∈ T_H(F)` and
`δ' ∈ T'_H(F)` satisfy `i_H(δ) = i'_H(δ') = γ_H`, and suppose the centralizer of `γ_H` in
`H(K)` lies in `i_H(T_H(K))` (`CentralizerLeImage F K iH γH`). Then there is an isomorphism
`ψ : T_H ≅ T'_H` over `F` with `i'_H ∘ ψ = i_H` and `ψ(δ) = δ'`. Proof: every point of
`i'_H(T'_H(K))` commutes with `γ_H = i'_H(δ')`, so `i'_H(T'_H(K)) ⊆ i_H(T_H(K))`, and
`exists_iso_comp_eq_of_le` gives `ψ`. Then `ψ(δ) = δ'` because `i'_H` is a closed immersion,
hence a monomorphism.
