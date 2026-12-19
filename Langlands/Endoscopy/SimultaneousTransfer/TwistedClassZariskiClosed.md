# Zariski closedness of quasi-semisimple twisted conjugacy classes

Module `Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosed`. It proves
`Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariskiClosedStatement` (module
`Langlands.Endoscopy.SimultaneousTransfer.TwistedClassZariski`) as the theorem
`Langlands.Endoscopy.SimultaneousTransfer.twistedClassZariskiClosed`.

## Statement

Let `k` be an algebraically closed field of characteristic zero, and `G` a connected reductive
group over `k`. Let `θ` be an automorphism of `G` some positive power of which is inner. Let
`p ∈ G(k)` be such that `σ = Int(p) ∘ θ` (`adjointAt θ p`) preserves a Borel pair `(B, T)`: it
restricts to automorphisms `e` of `B` and `d` of `T`. Then the twisted class
`{g⁻¹ p θ(g) | g ∈ G(k)}` is the set of rational points of a closed subset of `G`. This is the
twisted form of Springer–Steinberg, *Conjugacy classes*, II.3.6 and II.3.8, as cited in the
statement module.

The proof uses neither the hypothesis that a power of `θ` is inner nor the characteristic. It
shows the conclusion for every algebraically closed field and every automorphism `θ` for which
`Int(p) ∘ θ` preserves a Borel pair.

## Proof

Rational points and the notation `x.left pt` are as in
`Langlands.Endoscopy.SimultaneousTransfer.TwistedClassSaturation`. The proof has six steps.

1. **The torus inside `B`.** The Borel pair consists of a Borel subgroup `i : B ⟶ G`, a maximal
   torus `j : T ⟶ G`, and `f : T ⟶ B` with `f ≫ i = j`. By `IsMaximalTorus.of_comp`, `f` is a
   maximal torus of `B`. The hypotheses `i ≫ σ = e ≫ i` and `j ≫ σ = d ≫ j` give
   `(f ≫ e) ≫ i = (d ≫ f) ≫ i`. Since `i` is a closed immersion, `f ≫ e = d ≫ f`.

2. **The orbit in `B`.** `B` is smooth, connected and solvable (`IsBorelSubgroup`), and affine
   as a closed subgroup of `G`. By `exists_isClosed_twistedOrbit_of_solvable`
   (`Langlands.Endoscopy.SimultaneousTransfer.TwistedClassBorelOrbit`), there is a closed
   `Y_B ⊆ B` whose rational points are the elements `c e(c)⁻¹`, `c ∈ B(k)`.

3. **Transfer to `G`.** On rational points `σ(x) = p θ(x) p⁻¹`, by `comp_innerIso_hom` and
   `constantPoint_self`. Hence `i(e(c)) = p θ(i(c)) p⁻¹`, and
   `i(c e(c)⁻¹) = i(c) p θ(i(c))⁻¹ p⁻¹`.

4. **A closed set with the right rational points.** Let `Y ⊆ G` be the preimage of the closed
   set `i(Y_B)` under right translation by `p⁻¹`. `Y` is closed, and by
   `exists_rationalPoint_of_mem_image` its rational points are the `x` with
   `x p⁻¹ = i(c e(c)⁻¹)` for some `c ∈ B(k)`. Equivalently, `x = i(c) p θ(i(c))⁻¹`: these points
   form the `B(k)`-twisted orbit of `p`.

5. **Stability.** For `b ∈ B(k)`, `i(b)⁻¹ y θ(i(b))` corresponds to `b⁻¹ c` when `y`
   corresponds to `c`. So the rational points of `Y` are stable under the twisted action of
   `B(k)`.

6. **Saturation.** `exists_isClosed_twisted_saturation` (in `TwistedClassSaturation`, with
   `τ = θ`) gives a closed `Z ⊆ G`. Its rational points are the `x` with `g⁻¹ x θ(g) ∈ Y` for some
   `g ∈ G(k)`.

   - If `g⁻¹ x θ(g) = i(c) p θ(i(c))⁻¹`, then `x = h⁻¹ p θ(h)` with `h = i(c)⁻¹ g⁻¹`.
   - Conversely, `x = h⁻¹ p θ(h)` gives `g⁻¹ x θ(g) = p` for `g = h⁻¹`, which is the point of `Y`
     with `c = 1`.

   So the rational points of `Z` are the twisted class of `p`.
