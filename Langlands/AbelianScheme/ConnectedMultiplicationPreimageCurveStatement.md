# Curves on abelian varieties with geometrically connected preimages under multiplication

Module `Langlands.AbelianScheme.ConnectedMultiplicationPreimageCurveStatement`,
namespace `Langlands.AbelianScheme`. The module states the proposition
`ConnectedMultiplicationPreimageCurveStatement` and does not prove it.

## Statement

The universe is `u`. For every field `k` in universe `u` with `Infinite k`
and every abelian scheme `A` over `Spec k` (an abelian variety over `k`),
there exist

- a scheme `C` in universe `u` with a morphism `c : C ⟶ Spec k`, and
- a morphism of schemes `i : C ⟶ A.X.left`,

such that

1. `IsSmoothProperCurve c` (module `Langlands.AbelianScheme.CurveAlbanese`):
   `C` is a smooth proper geometrically connected curve over `k`;
2. `i ≫ A.X.hom = c`: `i` is a `k`-morphism;
3. for every natural number `n` with `(n : k) ≠ 0`, the morphism
   `pullback.snd (hom (multiplication A n)) i ≫ c` is geometrically connected
   (Mathlib's `GeometricallyConnected`).

In condition 3, `multiplication A n` is the endomorphism `n • 𝟙 A` of `A`
(module `Langlands.AbelianScheme.MultiplicationSpecialization`, with `n`
cast to `ℤ`) and `hom (multiplication A n) : A.X.left ⟶ A.X.left` is its
underlying morphism of schemes, multiplication by `n`, written `[n]`. The
fibre product `pullback (hom (multiplication A n)) i` is `A ×_{[n], A, i} C`,
the preimage `[n]⁻¹(C)` of the curve under multiplication by `n`; it is a
scheme over `k` through the second projection to `C` followed by `c`, and
condition 3 says that it is geometrically connected over `k`. The condition
`(n : k) ≠ 0` says that `n` is positive and prime to the characteristic of
`k`.

The statement does not require `i` to be a closed immersion.

## Relation to the source

J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (Storrs, 1984),
Springer 1986, author's revision of June 12, 2021 (registered as
`milne-jacobian-varieties-1986-author-2021`), proof of Theorem 10.1 (PDF
p. 34):

- Lemma 10.3 as printed: let `V` be a nonsingular projective variety of
  dimension at least 2 over `k` and `Z` a hyperplane section of `V`; then
  for any finite map `π` from a nonsingular variety `W` to `V`, `π⁻¹(Z)` is
  geometrically connected. The proof works over an algebraic closure: by
  Lemma 10.2 the pullback of the ample divisor `Z` along the finite map `π`
  is ample, so `π⁻¹(Z)` is the support of an effective ample divisor on `W`,
  and such a support is connected when `W` is a nonsingular projective
  variety of dimension at least 2 (Hartshorne, III, 7.9).
- For `dim A > 1`, fix an embedding of `A` in projective space; by
  Bertini's theorem (Hartshorne, II, 8.18) and because `k` is infinite there
  is a hyperplane `H` defined over `k` with `A ∩ H` nonsingular and
  geometrically connected. Repeating `dim A - 1` times gives a nonsingular
  curve `C` on `A` cut out by a linear subspace, and Milne applies Lemma
  10.3 several times to conclude that `π⁻¹(C)` is geometrically connected
  for every nonsingular variety `W` and finite map `π : W → A`.

The printed lemma omits a condition on the source that its proof needs: the
connectedness theorem of Hartshorne, III, 7.9 requires `W` to be projective
of dimension at least 2. Without it the lemma fails: over the complex
numbers, the smooth conic `W : xy = z²` in `V = ℙ²` is a finite map to `V`,
and the line `Z : z = 0` pulls back to the two points `[1:0:0]` and
`[0:1:0]`. For the same reason the conclusion for arbitrary finite maps
`π : W → A` is not available, for example when `W` is a curve on `A`.

The Lean statement uses only the case `W = A`, `π = [n]` with `n` prime to
the characteristic, where the argument goes through. By J. S. Milne,
*Abelian varieties*, in the same volume, author's revision of January 2,
2022 (registered as `milne-abelian-varieties-1986-author-2022`), Theorem 8.2
(PDF p. 13), `[n]` is an isogeny, in particular finite and surjective, and
it is étale because the characteristic does not divide `n`. Let
`A = V₀ ⊃ V₁ ⊃ ⋯ ⊃ V_{d-1} = C` (`d = dim A`) be the successive hyperplane
sections, each nonsingular and geometrically connected, and `Wⱼ = [n]⁻¹(Vⱼ)`.
Then `W₀ = A` is a nonsingular, projective, geometrically connected variety
of dimension `d`. If `Wⱼ` is nonsingular, projective and geometrically
connected of dimension `d - j ≥ 2`, then `Wⱼ → Vⱼ` is finite, étale and
surjective, so `Wⱼ₊₁` is the inverse image of the hyperplane section
`Vⱼ₊₁` of `Vⱼ`, an effective ample divisor on `Wⱼ` (Lemma 10.2), hence
geometrically connected (Hartshorne, III, 7.9); it is nonsingular because it
is étale over the nonsingular `Vⱼ₊₁`, and it has dimension `d - j - 1`. After
`d - 1` steps, `W_{d-1} = [n]⁻¹(C)` is geometrically connected. The
restriction to `n` prime to the characteristic is what makes the successive
inverse images nonsingular. The final step of the proof of Theorem 10.1 uses
an integer `n > 1` prime to the characteristic (see
`ConnectedMultiplicationPreimageGenerationStatement`).

The source's curve `C ⊆ A` with its inclusion gives the data of the
statement when `dim A > 1`. The source treats `dim A ≤ 1` separately
("all elliptic curves are their own Jacobians"); in the Lean statement these
cases are covered as follows:

- `dim A = 1`: `A` is itself a smooth proper geometrically connected curve;
  take `C = A` and `i` the identity, so that `[n]⁻¹(C)` is isomorphic to `A`,
  which is geometrically connected.
- `dim A = 0`: `A` is `Spec k`; take for `C` any smooth proper geometrically
  connected curve over `k`, for instance the projective line, and for `i`
  its structure morphism, so that `[n]⁻¹(C)` is isomorphic to `C`.
