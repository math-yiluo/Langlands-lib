# Corollaries 3.7(1) and 3.8 of Kaletha 2016

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557), Corollary 3.7 (printed p. 575), Corollary 3.8 and its proof (pp. 576–577), and the
consequence for inner twists in §5.1 (p. 592). Definitions are in
`Langlands.Endoscopy.Rigid.Cohomology` and `Langlands.Endoscopy.Rigid.InnerTwist`. This file states
the results and does not prove them.

- `AnisotropicTorusRestrictionStatement` (Corollary 3.7(1)): if `G` is connected reductive and has
  a maximal torus `T` that is anisotropic (`IsAnisotropic`, split rank zero), then the restriction
  `H¹(u → W, Z → G) → Hom(u, Z)^Γ` of (3.5) is surjective. The source's argument: `H²(Γ, T) = 0`
  for anisotropic `T`, so (3.5) for `T` gives surjectivity for `T`, hence for `G`.
- `DerivedCentreRigidificationStatement` (Corollary 3.8): let `Z = Z(G_der)` be the
  scheme-theoretic centre of the derived subgroup (`IsDerivedSubgroup d`,
  `IsSchemeTheoreticCenter zd`, `z = zd ≫ d`), `q : G → Ḡ` a homomorphism surjective on `K`-points
  with kernel `Z(K)` (as for `Ḡ = G/Z`), and `a : Ḡ → G_ad` with `q ≫ a` the adjoint quotient. Then
  `H¹(u → W, Z → G) → H¹(Γ, Ḡ)` reaches every class with a locally constant representative and
  `H¹(Γ, Ḡ) → H¹(Γ, G_ad)` is surjective. If `F` is `p`-adic and `G` is split
  (`HasSplitMaximalTorus`), both maps are injective. If `F ≅ ℝ` and `G` is split, the second map is
  injective and the first has trivial kernel (its other fibres can be non-trivial: the source's
  remark for `SL₂/ℝ`).

Since `H¹(Γ, G_ad)` classifies inner twists of `G`, the surjectivity says that every inner twist
`ψ : G → G'` underlies a rigid inner twist `(ψ, z)` with `z ∈ Z¹(u → W, Z(G_der) → G)`
(Kaletha §5.1), uniquely up to isomorphism when `F` is `p`-adic and `G` split.
