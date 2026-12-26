# Rigid cocycles of `SL₂`: the restriction to `u` and singular fixed matrices

Module `Langlands.Endoscopy.Rigid.SL2RigidRestriction`, namespace `Langlands.Endoscopy.Rigid.SL2`.

Setting: `K/F` Galois (separably closed `K` and characteristic `0` where stated), `W` an extension
`1 → u → W → Γ → 1` (`UExtension F K`), and rigid cocycles
`z : RigidCocycle W (SpecialLinearGroup (Fin 2) K) center`, where `center = μ₂ = {±1}`
(`Langlands.Endoscopy.Rigid.SL2.center`). This module proves three facts used for
`SL2RigidH1Statement` (module `Langlands.Endoscopy.Rigid.SL2Statement`); the assembly is in
`Langlands.Endoscopy.Rigid.SL2RigidH1Proof`.

Mathematical origin: the facts are the `SL₂` case of the structure of `H¹(u → W, Z → G)` in
T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016) (source id
`kaletha-rigid-inner-forms-2016`), §3–§5. The proofs below are direct computations with
`2 × 2` matrices and do not follow Kaletha's route through Tate–Nakayama duality.

## The centre and its scalar

- `centerScalar : center →* Kˣ` sends `r · 1` to `r` (via Mathlib's
  `SpecialLinearGroup.center_equiv_rootsOfUnity'`); it is injective and its values square to `1`
  (`centerScalar_injective`, `centerScalar_sq`).
- `smul_eq_self_of_mem_center`: Galois automorphisms fix `±1`; `smul_mem_center`.
- `restrictScalar W z : U F K →* Kˣ` is the scalar of the restriction `restrictCocycle W z`, which
  has central values (`restrictCocycle_mem`). `restrictCocycle_eq_iff` and
  `restrictCocycle_eq_one_iff` reduce equality (and triviality) of restrictions to the scalars.

## (A) Non-trivial restrictions coincide

`restrictCocycle_eq_of_ne_one W hsurj (h₁ : restrictCocycle W z₁ ≠ 1)
(h₂ : restrictCocycle W z₂ ≠ 1) : restrictCocycle W z₁ = restrictCocycle W z₂`, assuming
`[IsSepClosed K] [CharZero K]` and the surjectivity `hsurj` of the level projections
`u → u_{E/F,n}` (supplied in applications by the Library theorem
`Langlands.Endoscopy.Rigid.levelProjSurjective`).

Proof. The restriction of a rigid cocycle is algebraic: it factors as `ψ ∘ levelProj i` for some
level `i` (`isAlgebraicHom_restrictCocycle`). Take a common level `j ≥ i₁, i₂`.
`exists_levelCharacter` shows that the scalar of the restriction is an invariant character of
`u_{E/F,n}` at level `j`: the composite `χ = centerScalar ∘ ψ ∘ transitionU` is well defined
because the level projection is surjective, it is Galois invariant because the restriction is
equivariant (`restrictCocycle_smul`) and `±1` is fixed by Galois, and the Library theorem
`SplitTorusVanishing.eq_levelCharacter` writes it as `levelCharacter j a`. Both characters take
values in `μ₂`. Evaluating on the elements `SplitTorusVanishing.singleR` built from a primitive
`n`-th root of unity (`HasEnoughRootsOfUnity.exists_isPrimitiveRoot`) gives `n ∣ 2a_k`, and
non-triviality gives `n ∤ a_k`. The arithmetic lemma `mod_eq_of_dvd_mul_two` then gives
`a₁ ≡ a₂ (mod n)`, so the characters agree (`levelCharacter_eq_of_sq`).

## (B) A singular fixed matrix gives the trivial class

`rigidH1_mk_eq_trivial_of_singular hinv hW z hX hX0 hdet`: for a local invariant `inv`
(`IsLocalInvariant F K inv`) and a canonical `W` (`W.IsCanonical inv`), with `F` of
characteristic `0` and `K` a separable closure, if `X ∈ twistedFixed W z.val`, `X ≠ 0` and
`det X = 0`, then `RigidH1.mk W z` is the trivial class.

Proof (`restrictCocycle_eq_one_of_singular`). The fixed condition multiplied out is
`z(w) · w(X) = X · z(w)` (`mul_map_eq_of_mem_twistedFixed`). Let `y = X e_k` be a non-zero
column of `X`. Then `z(w) · w(y) = X · (z(w) e_k)` lies in the image of `X`, which is the line
`K y` because `det X = 0` (`cross_mulVec`, `eq_smul_of_cross_eq_zero`). So
`z(w) · w(y) = λ(w) · y` for a function `λ : W → Kˣ`, non-vanishing because `z(w)` is invertible.
`λ` is a locally constant cocycle of `W` in `𝔾_m(K)`, and its restriction to `u` is
`restrictScalar W z`, an invariant level character by `exists_levelCharacter` (with
`levelProjSurjective`). By the Library theorem `SplitTorusVanishing.gm_coboundary` (for a
canonical `W`), `λ(w) = a⁻¹ w(a)`, so its restriction to `u` is trivial and the restriction of `z`
is trivial. The Library theorem `rigidH1_mk_eq_trivial_of_restrictCocycle_eq_one` (module
`SL2PairingCohomology`) then gives the trivial class. Its Hilbert 90 hypothesis is
`sl2_hilbert90`, a restatement of `Langlands.LinearAlgebra.SpecialLinearGalois.exists_coboundary`.

## (C) The trivial class has a singular fixed matrix

`exists_singular_of_rigidH1_mk_eq_trivial`: if `RigidH1.mk W z` is trivial then some
`X ∈ twistedFixed W z.val` has `X ≠ 0` and `det X = 0`. If `z(w) = a · w(a)⁻¹`, then
`X = a E₀₀ a⁻¹` works, where `E₀₀ = unitMatrix` is Galois fixed (`unitMatrix_map`), non-zero and
of determinant `0` (`unitMatrix_ne_zero`, `det_unitMatrix`).

## Auxiliary results

`isLocallyConstant_apply_galois` and `isLocallyConstant_smul` (the Galois action on `K` and on
`SL₂(K)` is locally constant in `σ`), `apply_eq_self_of_sq_eq_one`, `units_smul_eq_self`,
`levelCharacter_mk`, `levelCharacter_eq_one_of_dvd`, `cross`, `mulVec_map_apply`.
