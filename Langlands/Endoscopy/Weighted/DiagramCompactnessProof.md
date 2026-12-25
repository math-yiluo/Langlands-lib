# Proof of compactness through the matching torus equation

`diagramCompactness` proves
[`DiagramCompactnessStatement`](DiagramCompactness.md), the compactness and
torsion comparison that Waldspurger, *A propos du lemme fondamental pondéré
tordu*, §5.1, takes from [9], Lemma 5.7(i). The proof is the norm argument
sketched on the statement page, carried out on geometric points.

Throughout, `A` is the separable closure of `F` as an `F`-algebra, with
`LocalGalois.Separable.sepClosureTopology`. The point groups carry the
evaluation topologies `affinePointsTopologicalSpace`. The proof supplies
these instances explicitly, as the statement does. Write `t`, `j` and `α`
for the maps on `A`-points induced by `D.t`, `D.u` and `D.α`, and `q` for
`diagramExtensionPoints D.ξ`. Write `θ = B.ad O.δ`, and
`N m = ∏ k < m, α^[k] a`.

## Compact elements

An element is compact when the closure of its cyclic subgroup is compact.
Private lemmas record four facts.

- Powers of compact elements are compact, since the cyclic closure of
  `x ^ m` lies in that of `x`.
- A continuous homomorphism into a Hausdorff group preserves compact
  elements. The image of the compact cyclic closure is compact, hence
  closed, and it contains the cyclic subgroup of the image.
- A closed embedding `i` reflects them. Closure commutes with images under
  `i`, so the cyclic closure of `x` is the inverse image of that of `i x`.
- In a Hausdorff topological group, `y` is compact when some `y ^ m` with
  `m > 0` is. Euclidean division puts every integral power of `y` in the
  union of the compact translates `y ^ r K` for `0 ≤ r < m`, where `K` is
  the cyclic closure of `y ^ m`. This is the argument of the private lemma
  `compact_of_power` in `ChartTopologyProof`.

Combining the first three: if `z` is compact, `z ^ m = i x` with `i` a
closed embedding, and `f` is continuous into a Hausdorff group, then
`f x` is compact.

## The coordinate and the norm

`O.action` identifies `θ` with the point map of `D.θ`. With `D.restrict`
this gives `θ (t s) = t (α s)`, and by induction
`(θ ^ m) (t s) = t (α^[m] s)`.

From the axioms of `TwistedSpace`, the chart coordinate of
`B.conj g (B.left b δ₀)` at `δ₀` is `g⁻¹ * b * B.ad δ₀ g`. The pair
`O.GeometricPair gamma δ` provides `a`, `g` and `h` with
`δ = B.conj g (B.left (t a) O.δ)` and `gamma = h * j (q a) * h⁻¹`. So the
coordinate `y` has group part `g⁻¹ * t a * θ g` and automorphism part `θ`.
Induction on `m` in the semidirect product gives

- `(y ^ m).left = g⁻¹ * t (N m) * (θ ^ m) g`, and
- `(y ^ m).right = θ ^ m`.

By the second part of `D.quotient`, every `s * (α s)⁻¹` lies in the kernel
of `q`. Hence `q ∘ α = q` and `q (N m) = q a ^ m`, so
`gamma ^ m = h * j (q (N m)) * h⁻¹`.

## Compactness

Suppose `m > 0` and `y ^ m = inl x` with `x` compact. The automorphism part
gives `θ ^ m = 1`, so `t (N m) = g * x * g⁻¹`, which is compact.

The group `D.G` is reductive, hence affine. By `D.maxT`, `D.t` is a closed
immersion, so the torus `D.T` is affine as well. Therefore
`isClosedEmbedding_affinePointsTarget` makes `t` a closed embedding, and
`N m` is compact.

The map `q` is continuous. `baseChangeCoeffContinuousMulEquiv` identifies
coefficient points with the rational points of the base changes, and
composition with `D.ξ` is continuous on those points by
`continuous_rationalPointMap`. Together with
`continuous_affinePointsTarget` for `j`, this makes `gamma ^ m` compact.

`D.H` is reductive, hence affine, so its points form a Hausdorff topological
group by `affinePointsT2Space` and `affinePointsIsTopologicalGroup`. The
positive-power lemma then gives compactness of `gamma`.

## Torsion

Forward direction: if `y ^ n = 1`, then `θ ^ n = 1` and
`g⁻¹ * t (N n) * g = 1`. Injectivity of `t` gives `N n = 1`, so
`gamma ^ n = 1` with the same exponent.

Reverse direction: suppose `gamma ^ r = 1` with `r > 0` prime to the
residue characteristic.

1. Conjugation and `j` are injective, so `q (a ^ r) = 1`. By `D.quotient`,
   `a ^ r = s * (α s)⁻¹` for some `s`.
2. `O.tame` gives `n > 0` prime to the residue characteristic with
   `D.θ ^ n = 1`. Using `Aut.mul_asIso`, `(θ ^ n)` is the point map of
   `D.θ ^ n`, so `θ ^ n = 1`. Injectivity of `t` then gives `α^[n] s = s`.
3. The factors of `(N n) ^ r` are `α^[k] s / α^[k+1] s`. The product
   telescopes (`Finset.prod_range_div'`) to `s / α^[n] s = 1`.
4. Since `θ ^ n = 1`, `y ^ n = inl (g⁻¹ * t (N n) * g)`, so `y ^ (n * r)`
   is `inl (g⁻¹ * t (N n ^ r) * g) = 1`. The exponent `n * r` is positive
   and prime to the residue characteristic.

## Realizations

For the first realization clause, the combination lemma makes `f x`
compact. The compactness clause then applies to `y ^ m = inl (f x)`.

For a `TwistedRealization B i k`, the left and right compatibilities give
`k O.δ * i g = i (θ g) * k O.δ`, since `B.right O.δ g = B.left (θ g) O.δ`.
Induction gives `k O.δ ^ m * i g = i ((θ ^ m) g) * k O.δ ^ m`. It also gives
`k δ ^ m = i ((y ^ m).left) * k O.δ ^ m`, starting from `k δ = i w * k O.δ`
for the chart coordinate `w` of `δ`.

Take `n` to be the order of `k O.δ`, which is positive because the order is
finite. Then `k O.δ ^ n = 1`, and injectivity of `i` gives `θ ^ n = 1`.
Hence `y ^ n = inl ((y ^ n).left)` and `k δ ^ n = i ((y ^ n).left)`. The
combination lemma with `f` the identity and the compactness clause finish
the proof.

The first clause only covers groups `R` in one fixed universe. So the
second clause applies the combination lemma directly instead of the first
clause.
