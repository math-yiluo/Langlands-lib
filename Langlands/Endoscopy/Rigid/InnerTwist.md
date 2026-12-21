# Rigid inner twists

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557), §5.1 (printed pp. 590–595). The cohomology is that of
`Langlands.Endoscopy.Rigid.Cohomology`.

## Isomorphisms over `K`

Kaletha's inner twist `ψ : G → G'` is an isomorphism of algebraic groups defined over `F̄`.
Here it is a `GroupScheme.LocalGroupIso G G' (pointTest F K)`: a family of group isomorphisms
on the points of `G` and `G'` over every scheme over `Spec K`, natural in the scheme, that is,
an isomorphism `G_K ≅ G'_K`. `pointTest F K` is the test object `Spec K → Spec F` of `K`-points,
and `isoPoints ψ : G(K) ≃ G'(K)` is the value of the family at the identity of `Spec K`.

## Rigid inner twists and their isomorphisms

- `RigidInnerTwist W G z` (realized by `z : Z → G`) consists of a group scheme `G'` over `F`
  (`target`), an isomorphism `ψ : G_K ≅ G'_K` (`iso`) and a rigid cocycle
  `z ∈ Z¹(u → W, Z → G)` (`cocycle`) with `ψ⁻¹ ∘ σ(ψ) = Ad(z̄(σ))` (`twist`). The source's
  condition concerns the image `z̄ ∈ Z¹(Γ, G_ad)`; for `w ↦ σ` the automorphism `Ad(z̄(σ))` of `G`
  is conjugation by `z(w) ∈ G(K)`, and `σ(ψ) = σ ∘ ψ ∘ σ⁻¹`. The condition is imposed on
  `K`-points: `ψ⁻¹(σ ψ(σ⁻¹ g)) = z(w) g z(w)⁻¹`. For `G` smooth (e.g. connected reductive in
  characteristic `0`) and `K` separably closed, `G(K)` is Zariski dense in `G_K`, so this is the
  identity of automorphisms of `G_K`.
- `RigidInnerTwist.Iso t₁ t₂` is an isomorphism `(f, g)`: `f : G₁ ≅ G₂` over `F` (`hom`) and
  `g ∈ G(K)` (`element`) with `z₂(w) = g z₁(w) w(g)⁻¹` and `ψ₂ ∘ Ad(g) = f ∘ ψ₁`, again on
  `K`-points. `IsIsomorphic` and `cohomologyClass` (the class of `z` in `H¹(u → W, Z → G)`)
  serve the classification statement.
- `RigidInnerTwist.trivial G z` is `(id, 1) : G → G`, with `trivialRigidCocycle`.

## The invariant `inv(δ, δ̇')`

- `RationalPoint K G` is `G(F)`, the Galois-fixed points of `G(K)`, and `pointCentralizer δ` the
  centralizer of `δ` in `G(K)`; for rational `δ` it is Galois stable and carries the induced
  action. For strongly regular semisimple `δ` it is `S(K)` for the maximal torus
  `S = Cent(δ, G)`, the case of the source.
- `StableConjugate t δ` is an object `δ̇' = (G', ψ, z, δ')` of Kaletha's category `𝒞_Z(δ)`:
  a rational point `δ'` of `G'` (`point`, `rational`) with a chosen `g ∈ G(K)` (`conj`) such that
  `ψ(g δ g⁻¹) = δ'`. The field `smooth` records that `σ ↦ σ g` is locally constant, which holds
  for every `K`-point of an algebraic group because it is defined over a finite extension.
- `invariantValue_mem` checks, as in the source ("one checks easily"), that
  `g⁻¹ z(w) w(g)` commutes with `δ`: the twist condition applied to `σ(g δ g⁻¹)` and the
  rationality of `δ` and `δ'` give `z(w) σ(g) δ σ(g)⁻¹ z(w)⁻¹ = g δ g⁻¹`.
- `invariantCocycle` is the cocycle `w ↦ g⁻¹ z(w) w(g)` in
  `Z¹(u → W, Z → S)`, `S(K)` the centralizer, and `invariant` its class `inv(δ, δ̇')`. Its
  restriction to `u` is that of `z`, because `Z` is central (`GroupScheme.IsCentral`). To see that
  restriction as an algebraic homomorphism into `S`, the definitions take the surjectivity of
  `u → u_{E/F,n}` on `K`-points as a hypothesis `hsurj`; Kaletha states this surjectivity in §3.1,
  and `LevelProjSurjectiveStatement` in `Langlands.Endoscopy.Rigid.InnerTwistStatement` records it.
