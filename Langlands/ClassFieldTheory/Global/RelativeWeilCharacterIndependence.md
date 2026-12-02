# Independence of continuous characters of `W_{E/K}` on Frobenius elements

The module `Langlands.ClassFieldTheory.Global.RelativeWeilCharacterIndependence` proves
two results about continuous characters of the relative Weil group `W_{E/K}`
(`RelativeWeilGroup c K E`) of a class family `c` with `IsArithmeticClassFamily c`. Here
`E/K` is a finite Galois extension of number fields. Both are in the namespace
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup`. In cocycle coordinates, the topology
on `W_{E/K}` is the product of the usual idele-class topology on `C_E` and the Krull
topology on `Gal(E/K)`.

## Characters come from Hecke characters

The theorem `exists_eq_reciprocityCharacter` writes every continuous character
`χ : W_{E/K} →ₜ* ℂˣ` pointwise as `reciprocityCharacter c K E δ` for some Hecke character
`δ` of `K`. With `T = transfer c K E : W_{E/K} → C_K`, this means `χ(x) = (δ (T x))⁻¹`.
Tate (1979), §1.1, printed pp. 3–4, gives `r_K : C_K ≃ W_Kᵃᵇ` and the relative quotient
(1.1.1). The kernel of that quotient is contained in the closed commutator subgroup
of `W_K`, so `r_K` also identifies `C_K` with the Hausdorff abelianization of `W_{E/K}`.
The displayed (1.2.2) on p. 4 gives norm compatibility.

*Proof.* The Library proves the factorization through the transfer as
`transferCharacterFactorization` (module
`Langlands.ClassFieldTheory.Global.RelativeWeilCharacterFactorization`). That theorem is
stated with the discrete topology `relativeGaloisTopology` on the Galois factor, which
agrees with the Krull topology there (`krullTopology_eq_relativeGaloisTopology`). The
cocycle product topology therefore agrees for the two instances, and `χ⁻¹` is continuous
in the topology required by the factorization. Applying the theorem to `χ⁻¹` gives `δ`
with `χ(x)⁻¹ = δ (T x)`. Inverting both sides gives the claimed equality.

## Vanishing on Frobenius powers

`eq_zero_of_mem_continuousCharacterSpan`: let `Φ : W_{E/K} → ℂ` lie in
`continuousCharacterSpan (RelativeWeilGroup c K E)`. That is the complex span of the
continuous characters, from `Langlands.Representation.Character.CosetCharacterSpan`.
Suppose that for all but finitely many finite places `w` of `K` there are:

- a place `t` of `E` above `w`;
- a reciprocity candidate `e` for `E_t`;
- a continuous homomorphism `ψ : W_{K_w} →ₜ* W_{E/K}` with `IsLocalRelativeWeilMap w t e ψ`;

such that `Φ (ψ(Fr_w) ^ k) = 0` for every `k > 0`. Here `Fr_w` is the geometric Frobenius
lift `Weil.Local.localGeometricFrobenius (padicField w)`. Then `Φ = 0`.

*Proof.* Write `Φ = ∑_i a_i χ_i` as a finite combination of distinct continuous characters.
By the first result `χ_i = reciprocityCharacter c K E δ_i`, and the Hecke characters `δ_i`
are distinct because the `χ_i` are. Let `S` consist of the following finite places:

- the places where some `δ_i` is ramified (`HeckeFunctionalEquation.exists_finset_isUnramifiedAt`);
- the places where `E/K` is ramified (`eventually_ramificationIdx_eq_one`);
- the places where the hypothesis on `Φ` fails.

At `w ∉ S`, take `t`, `e` and `ψ` from the hypothesis. Since `E/K` and each `δ_i` are
unramified at `w` and `Fr_w` has degree one (`localGeometricFrobenius_degree`),
`reciprocityCharacter_eq_finiteUniformizerValue` gives
`χ_i(ψ(Fr_w)) = δ_{i,w}(ϖ_w)`, the value of `δ_i` at a uniformizer of `K_w`. By
`HeckeCharacter.finiteComponent_eq_finiteUniformizerValue` this value is the same for every
uniformizer. The hypothesis therefore reads

`∑_i a_i δ_{i,w}(π)^k = 0`

for every uniformizer `π` of `K_w` and every `k > 0`. Rank-one power-trace independence
(`Langlands.Automorphic.Unramified.heckePowerTraceIndependence`) gives `a_i = 0` for all
`i`, so `Φ = 0`.

## Sources

- Tate, *Number theoretic background* (1979), §1.1, printed pp. 3–4, for `r_K` and the
  relative quotient (1.1.1). The displayed (1.2.2) on p. 4 gives norm compatibility.
- `Langlands.ClassFieldTheory.Global.RelativeWeilGroup.transferCharacterFactorization`
  supplies the factorization through the transfer used in the proof.
- Jacquet–Shalika, *On Euler products and the classification of automorphic forms II*
  (1981), Theorem 4.2, for the independence of power traces in rank one.
