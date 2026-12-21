# The cohomology set `H¹(u → W, Z → G)`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016) (source id `kaletha-rigid-inner-forms-2016`, SHA-256
`fc4f584d6b8c10fed3995b96f68d7869abde5231a6cacdea318badbb42210b4b`; PDF page = printed
page − 557), §3.2 (printed p. 572), §3.3 (pp. 573–577: the sequence (3.5), Proposition 3.6),
§5.1 (p. 591, the convention for isomorphisms). The extension `W` and the group `u(K)` are those
of `Langlands.Endoscopy.Rigid.Gerbe`.

## The generic layer

The definitions are made for an arbitrary extension `W : UExtension F K`, a group `G` with an
action of `Γ = Gal(K/F)` (in the application `G(K)`) and a subgroup `Z` (in the application
`Z(K)`).

- `UExtension.pointAction`: `W` acts on `G` through `W → Γ`; this is Kaletha's inflation of the
  Galois action on `G(K)` to `W`. `UExtension.proj_incl` records that `u` acts trivially.
- `IsRigidCocycle W G Z z` for a left cocycle `z : W → G`
  (`z(vw) = z(v) · v z(w)`, `TwistedConjugacy.Cocycle`): `z` is locally constant, i.e.
  continuous for the discrete topology on `G`, and its restriction to `u` is an algebraic
  homomorphism `u → Z` (`IsAlgebraicHom`). This is `Z¹(u → W, Z → G)` of §3.2.
- `RigidH1 W G Z` is `H¹(u → W, Z → G) = Z¹(u → W, Z → G)/B¹(W, G)`: rigid cocycles modulo
  `z₂(w) = g z₁(w) w(g)⁻¹`, written in the convention of `TwistedConjugacy.cohomologySetoid`
  (`z₂(w) = a⁻¹ z₁(w) w(a)` with `a = g⁻¹`).
- `inflation`: `H¹(Γ, G) → H¹(u → W, Z → G)`, `[c] ↦ [c ∘ proj]`, the first map of (3.5). Its
  source is `StableOrbit.LocallyConstantH1`, the classes with a locally constant (continuous)
  representative; the definition chooses one representative, and the class of the inflation
  does not depend on the choice because cohomologous Galois cocycles inflate to cohomologous
  cocycles.
- `InvariantHom F K Z` is `Hom(u, Z)^Γ`: algebraic homomorphisms `u → G` with values in `Z`
  that are Galois equivariant.
- `restrictCocycle` restricts a rigid cocycle to `u`; it is a homomorphism because `u` acts
  trivially. For `Z` central and Galois stable, `restrictCocycle_smul` proves equivariance:
  `z(w x w⁻¹) = w·z(x)`, from `w x w⁻¹ = proj(w)·x` (`UExtension.conj_incl`), the cocycle
  identity and `w·z(w⁻¹) = z(w)⁻¹` (`cocycle_smul_inv`). `restriction` is the second map of
  (3.5); it is well defined on classes because `Z` is central (`restrictCocycle_congr`).
- `mapRigidCocycle`, `RigidH1.map`: functoriality in `[Z → G]` for an equivariant
  homomorphism `f : G → G'` with `f(Z) ⊆ Z'`.
- `toQuotientH1`: the map `a : H¹(u → W, Z → G) → H¹(Γ, Ḡ)` of Proposition 3.6 for an
  equivariant homomorphism `q : G → Ḡ` killing `Z`. For a rigid cocycle `z` the function
  `q ∘ z` is constant on the fibres of `W → Γ` (`quotient_cocycle_congr`: `q(z(x w)) =
  q(z(x)) q(z(w))` and `z(x) ∈ Z`), so `σ ↦ q(z(s(σ)))` is a Galois cocycle for any section `s`
  (`quotientCocycle`, with `s = Function.surjInv`). The target is the full set `H1 Γ Ḡ`; the
  class has a locally constant representative, which the statements use.

## The scheme layer

For group schemes `Z, G` over `F` and a homomorphism `z : Z → G`:

- `pointSubgroup K z` is the image of `Z(K) → G(K)`; for a monomorphism it is `Z(K)`.
- `SchemeRigidH1 W z` is `H¹(u → W, Z → G)` computed on `K`-points
  `G.affinePoints (CommAlgCat.of F K)` with the Library's Galois action
  (`GroupScheme.GaloisPoint.coefficientAction`).
- `affinePointsTarget_smul`: homomorphisms of group schemes are Galois equivariant on
  `K`-points; `smul_mem_pointSubgroup`: `Z(K)` is Galois stable.
- `pointSubgroup_le_center`: for `z` central in the sense of `GroupScheme.IsCentral`, `Z(K)`
  is central in `G(K)`.
- `schemeInflation` (from `LocalDuality.SchemeH1 F K G`), `schemeRestriction` (for central
  `z`), `schemeMap` (for a morphism of the category `𝒜` of §3.2: `f : G → G'`,
  `g : Z → Z'` with `z ≫ f = g ≫ z'`) and `schemeToQuotient` (for `q : G → Ḡ` killing `Z` on
  `K`-points).

`H¹` of an affine algebraic group over a field of characteristic `0` only depends on the
Galois group `G(K)`, and finite algebraic groups are determined by their Galois modules of
`K`-points; this is why the cohomology is defined on points.
