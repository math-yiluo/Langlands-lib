# Products of rational points through a neighbourhood of the identity

Let `k` be a field. For a group scheme `M` over `k` and a set `S` of rational points,
`rationalPointClosure M S` is the set of rational points whose closed-point location lies in the
Zariski closure of the locations of the points of `S`.

## Transport along a morphism

`comp_mem_rationalPointClosure_of_hom` takes a morphism `Φ : P → M` of the underlying schemes of
two group schemes over `k`, a set `S` of rational points of `P` and a set `S'` of rational
points of `M`. If `s ≫ Φ` lies in the rational-point closure of `S'` for every `s ∈ S`, then
`x ≫ Φ` lies in it for every `x` in the rational-point closure of `S`. It is the version of
`comp_mem_rationalPointClosure` with two different schemes, and has the same proof: a
continuous map sends the closure of a set into the closure of its image.

## Slicing

Now let `k` be algebraically closed. `map_mul_map_mem_rationalPointClosure` takes
homomorphisms `φ : P → M` and `ψ : Q → M` of group schemes over `k`, where the underlying
schemes of `P` and `Q` are irreducible and locally of finite type over `k`, and an open subset
`Ω` of `M` that contains the location of the identity. Suppose that every product
`φ(p) ψ(q)` of rational points `p` of `P` and `q` of `Q` whose location lies in `Ω` belongs to a
set `S`. Then every product `φ(p) ψ(q)` lies in the rational-point closure of `S`. No
irreducibility or finiteness is assumed of `M`.

### Proof

First fix `q` with `ψ(q)` located in `Ω`. Right multiplication by the point `ψ(q)` is a
morphism of schemes (`exists_comp_eq_mul_right`), so `Φ = φ ≫ (· ψ(q))` is a morphism
`P → M` with `p' ≫ Φ = φ(p') ψ(q)` on rational points. The open set `V = Φ⁻¹(Ω)` of `P` contains
the identity, since `Φ(1) = ψ(q)`. By `rationalPointClosure_located_eq_univ` (density of the
rational points located in a nonempty open subset of an irreducible scheme locally of finite
type over an algebraically closed field, using that such a scheme is Jacobson), every rational
point `p` lies in the rational-point closure of the points located in `V`. For those points
`φ(p') ψ(q)` is located in `Ω` and so belongs to `S` by hypothesis. The transport lemma above
then gives `φ(p) ψ(q)` in the rational-point closure of `S`.

For arbitrary `q`, fix `p` and use left multiplication by `φ(p)` (`exists_comp_eq_mul_left`):
`Ψ = ψ ≫ (φ(p) ·)` satisfies `q' ≫ Ψ = φ(p) ψ(q')`. The open set `ψ⁻¹(Ω)` of `Q` contains the
identity, so every `q` lies in the rational-point closure of the points `q'` with `ψ(q')`
located in `Ω`. By the first step, `φ(p) ψ(q')` is in the rational-point closure of `S` for
these `q'`, and the transport lemma applied to `Ψ` gives the claim.

## Origin

The statement is used in the special fibre of an integral model, for the product of two
opposite root factors. There an ordered-product inclusion is first known for those products
that lie in an open cell; slicing extends it to containment in the closure of the ordered
product for all such pairs. This is a step in an alternative verification of hypothesis (4) of
Lemma 8.5.4 in the proof of Theorem 8.5.2 of Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023). The source verifies that hypothesis differently, on printed p. 313 (PDF
p. 344), by comparing tangent spaces and intersecting open images in the special fibre. The
argument here separates the two variables and uses density of rational points in nonempty open
subsets of irreducible schemes.
