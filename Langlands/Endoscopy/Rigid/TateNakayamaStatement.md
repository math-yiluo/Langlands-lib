# The isomorphism `Ȳ_{+,tor} → H¹(u → W)` for tori: statements

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`), Fact 4.1 (printed
p. 578), §4.2 (p. 580) and Theorem 4.8 (p. 586). Definitions are in
`Langlands.Endoscopy.Rigid.TateNakayama`. This file states the results and does not prove
them.

- `YbarPlusTorNormStatement` (Fact 4.1, first assertion): for a level whose field splits
  `S̄`, every class in `Ȳ_{+,tor}` has a representative `ȳ` with `N_{E/F} ȳ = 0`, and every such
  `ȳ` has a torsion class. In Kaletha's notation `Ȳ^N_+ = Ȳ_{+,tor}`.
- `TorusIsomorphismUniquenessStatement` (§4.2): two families with the properties of
  `IsKalethaTorusFamily` agree. The source proves this in three steps: anisotropic tori
  (a homomorphism from a divisible group to a finite group vanishes), arbitrary tori through
  the maximal anisotropic subtorus and Proposition 3.5, and connected reductive groups through
  fundamental tori; the statement here concerns tori, the setting of Theorem 4.8.
- `TorusIsomorphismExistenceStatement` (Theorem 4.8): for a local field of characteristic `0`
  and the canonical extension, such a family exists: additive bijections
  `ι : Ȳ_{+,tor}(Z → S) → H¹(u → W, Z → S)`, natural on `𝒯`, equal to the Tate–Nakayama
  isomorphism `λ ↦ c ∪ λ` for `Z = 1`, and lifting the map (4.2) to `Hom(u, Z)^Γ`.

The source constructs `ι(λ̄)` as the class of `x ⊠ σ ↦ φ_{λ̄,k}(x) · (l_k c_k ⊔ n_k λ̄)(σ)` on the
explicit realization of `W` of §4.5 (Lemma 4.7), and proves bijectivity by the five lemma
applied to (3.5), Fact 4.1 and Tate–Nakayama duality. The statements here characterize `ι`
through its properties and do not depend on that realization.
