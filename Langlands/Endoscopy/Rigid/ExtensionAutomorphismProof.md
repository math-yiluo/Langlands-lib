# Automorphisms of an extension of `Γ` by `u` are inner by `u`

Module: `Langlands.Endoscopy.Rigid.ExtensionAutomorphismProof`.

The theorem `Langlands.Endoscopy.Rigid.extensionAutomorphism` proves
`Langlands.Endoscopy.Rigid.ExtensionAutomorphismStatement` of
`Langlands/Endoscopy/Rigid/GerbeStatement.lean`: let `K` be a separable closure of a field `F`
(`IsSepClosure F K`) and `inv : H²(Γ, Kˣ) → ℚ/ℤ` a map satisfying `IsLocalInvariant F K`. For
every extension `W` of `Γ = Gal(K/F)` by `u` (`UExtension F K`) and every continuous group
automorphism `e : W ≃* W` with `e(incl x) = incl x` for every `x ∈ u(K)` and
`proj (e w) = proj w` for every `w ∈ W`, there is `x ∈ u(K)` with
`e(w) = incl(x) · w · incl(x)⁻¹` for all `w ∈ W`. This is the remark of T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of
Math. 184 (2016) (source id `kaletha-rigid-inner-forms-2016`), §3.2 (printed pp. 572–573), that
such an automorphism is conjugation by an element of `u`, a consequence of `H¹(Γ, u) = 0`
(Theorem 3.1).

## Proof

`extensionAutomorphism_of_firstCohomologyVanishing` proves
`UFirstCohomologyVanishingStatement → ExtensionAutomorphismStatement`, and
`extensionAutomorphism` applies it to the Library theorem
`Langlands.Endoscopy.Rigid.uFirstCohomologyVanishing` (module
`Langlands.Endoscopy.Rigid.UFirstCohomology`). The reduction runs as follows; the compactness of
`u(K)` it uses is `Langlands.Endoscopy.Rigid.Transgression.compactSpace_U` (module
`Langlands.Endoscopy.Rigid.TransgressionProof`).

1. For every `w ∈ W`, `e(w) w⁻¹` lies in the kernel of `proj`, which is the image of `incl`
   (`UExtension.range_incl`); a choice defines `g : W → u(K)` with `incl (g w) = e(w) w⁻¹`.
2. `g` is continuous: `incl` is a continuous injection from the compact space `u(K)` to the
   Hausdorff space `W`, hence a closed embedding, and `incl ∘ g = (w ↦ e(w) w⁻¹)` is continuous.
3. `g` is constant on the fibres of `proj`: if `proj w = proj w'` then `w' = w · incl z` for some
   `z`, and `e(w') w'⁻¹ = e(w) incl(z) incl(z)⁻¹ w⁻¹ = e(w) w⁻¹`.
4. Choosing any (not necessarily continuous) section `s` of `proj`, set `c(σ) = g(s(σ))`; by
   step 3, `g = c ∘ proj`. Since `proj` is a continuous surjection from the compact space `W` to
   the Hausdorff space `Γ` (the Krull topology is Hausdorff, Mathlib's `krullTopology_t2`), it is
   a quotient map (`Topology.IsQuotientMap.of_surjective_continuous`), so `c` is continuous.
5. `c` is a crossed homomorphism: with `w = s(σ)`, `w' = s(τ)`,
   `e(ww')(ww')⁻¹ = (e(w) w⁻¹) · w (e(w') w'⁻¹) w⁻¹`, and conjugation by `w` induces the action
   of `σ = proj w` on `u` (`UExtension.conj_incl`), so `c(στ) = c(σ) · σ c(τ)` by injectivity of
   `incl`.
6. `H¹(Γ, u) = 0` gives `x ∈ u(K)` with `c(σ) = x⁻¹ · σ x` for all `σ`. Then for every `w`,
   `e(w) w⁻¹ = incl(x)⁻¹ · w incl(x) w⁻¹`, so `e(w) = incl(x⁻¹) · w · incl(x⁻¹)⁻¹`: `e` is
   conjugation by `x⁻¹`.

The reduction uses only the continuity of `e`, the two hypotheses on `e`, and the structure of an
extension (compact Hausdorff `W`, continuous injective `incl` with image the kernel of the
continuous surjection `proj`, conjugation inducing the Galois action on `u`); it is the argument
indicated in the source.

## Axioms

`extensionAutomorphism` depends only on `propext`, `Classical.choice` and `Quot.sound`.
