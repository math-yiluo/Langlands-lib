# Finiteness of `H¹(u → W, Z → G)`, proof

The module `Langlands.Endoscopy.Rigid.RigidH1FiniteProof` proves

`Langlands.Endoscopy.Rigid.rigidH1Finite : RigidH1FiniteStatement`.

`RigidH1FiniteStatement` is stated in [`CohomologyStatement`](CohomologyStatement.md). It is
T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), Lemma 3.4.
Let `F` be a field with separable closure `K`, and let `inv : H²(Gal(K/F), K^×) → ℚ/ℤ` satisfy
`IsLocalInvariant F K inv` (module [`Gerbe`](Gerbe.md)). So `F` is a nonarchimedean local field
of characteristic `0`, or `F ≅ ℝ`, or `F ≅ ℂ`. Let `W` be an extension of
`Gal(K/F)` by `u`, `G` an affine `F`-group scheme locally of finite type, and `z : Z → G` a
monomorphism from a finite group scheme onto a central subgroup. Then `H¹(u → W, Z → G)` (the
type `SchemeRigidH1 W z`) is finite.

## Proof

The proof is a single term that composes two Library theorems:

- `rigidH1FiniteReduction : RigidH1FiniteReductionStatement` (module
  [`RigidH1FiniteReduction`](RigidH1FiniteReduction.md)) says that
  `LocalDuality.InnerFormH1FiniteStatement` implies `RigidH1FiniteStatement`. This is Kaletha's
  argument for Lemma 3.4. `Hom(u, Z)^Γ` is finite. Each fibre of the restriction map
  `H¹(u → W, Z → G) → Hom(u, Z)^Γ` injects into the `H¹` of the twisted Galois action
  `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` on `G(K)`, where `c : Gal(K/F) → G(K)` is locally constant with
  defect in `Z(K)`.
- `LocalDuality.innerFormH1Finite : InnerFormH1FiniteStatement` (module
  [`InnerFormH1FiniteProof`](../LocalDuality/InnerFormH1FiniteProof.md)) is the theorem of
  Borel–Serre for these twisted actions (J.-P. Serre, *Galois cohomology*, III §4.3, Theorem 4).
  It says that such an action has finitely many classes of locally constant cocycles.

`rigidH1Finite` is `rigidH1FiniteReduction LocalDuality.innerFormH1Finite`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
