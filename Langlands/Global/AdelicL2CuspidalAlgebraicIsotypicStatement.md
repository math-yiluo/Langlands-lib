# Algebraic isotypic components of the cuspidal finite vectors

`Langlands.Global.AdelicL2CuspidalAlgebraicIsotypicStatement` concerns a connected
reductive group `G` over a number field `F`, the canonical quotient `[G]` with its
canonical measure, and an irreducible closed invariant subspace `V` of `L²([G])`
contained in the cuspidal subspace `S = canonicalFullAEL2CuspidalSubmodule`. Consider the
vectors of `S` that are smooth for `G(F_∞)`, finite for the archimedean maximal compact
subgroup `K_∞` and fixed by an open subgroup of `G(𝔸_f)`. The statement says that the sum
of all subspaces of these vectors that are `(𝔤, K_∞) × G(𝔸_f)`-modules isomorphic to the
finite vectors `V_fin` of `V` equals the space of finite vectors of the `V`-isotypic part
of the unitary representation `S`.

## Hypotheses

- `G` is an affine group scheme of finite type over `Spec F`, connected reductive
  (`hG`), with structure morphism smooth of relative dimension `d` (`hsmooth`).
- `rho : MatrixRepresentation G (Fin N)` is a homomorphism of group schemes from `G` to
  `GL_N` with `0 < N`, and `IsClosedSubgroup rho` says that its underlying morphism of
  schemes is a closed immersion.
- `hPD : ParabolicDynamicStatement` is the explicit argument used by
  `canonicalFullAEL2CuspidalSubmodule` in the construction of the cuspidal subspace; the
  Library theorem `Langlands.GroupScheme.parabolicDynamic` proves it.
- `K` is a maximal compact subgroup of `G(𝔸_F)`
  (`AdelicGroupPoints.IsMaximalCompactSubgroup`), and `K_∞` is its archimedean part, the
  preimage of `K` under the inclusion `ofInfinite` of `G(F_∞)` into `G(𝔸_F)`.
- `V` is an irreducible closed invariant subspace
  (`Langlands.Analysis.IsIrreducibleSubrepresentation`) for the right regular
  representation `canonicalL2RightAction` of `G(𝔸_F)` on `L²([G])`, and `V ≤ S`. `R` is
  the same representation by bounded operators (`canonicalL2BoundedRightAction`), and `π`
  its restriction to `G(F_∞)` along `ofInfinite`.

`smoothChartedSpace F G hsmooth` makes `G(F_∞)` a charted space modelled on the real
vector space `smoothModel F d`, and `I = 𝓘(ℝ, smoothModel F d)`. A vector `x` lies in
`Langlands.Archimedean.smoothVectors I π` when its orbit map `g ↦ π g x` from `G(F_∞)` to
`L²([G])` is real `C^∞`. For `X` in `smoothModel F d`, the tangent space at the identity,
`lieDerivative I π X x` is `mfderiv` of the orbit map at the identity applied to `X`.
Mathlib's `mfderiv` is defined as zero when the map is not differentiable at the point, so
`lieDerivative I π X x` is a genuine derivative exactly when the orbit map of `x` is
differentiable at the identity. For a smooth vector `x` it is the derivative; since the
derivative of a smooth vector is again a smooth vector (the smooth vectors form a
`𝔤`-module), the iterated derivatives are genuine as well.
The embedding `rho` and the integer `N` do not occur in the conclusion.

`Fn = canonicalL2FiniteSubmodule hG K` is the space of finite vectors of `L²([G])`: vectors
whose `K_∞`-translates span a finite-dimensional space and which are fixed by some open
subgroup of `G(𝔸_f)`. The finite vectors of `V` are `V ⊓ Fn`, and those of `S` are `S ⊓ Fn`.

## Conclusion

Two subspaces of `L²([G])` are equal.

The first is the supremum, that is the sum, of all subspaces `M` with the following
properties:

- `M ≤ S ⊓ Fn ⊓ smoothVectors I π`, so `M` consists of cuspidal finite vectors that are
  smooth for `G(F_∞)`;
- `M` is stable under `R(k)` for `k` in `K_∞`, under `R(l)` for `l` in `G(𝔸_f)` acting
  through `ofFinite`, and under `lieDerivative I π X` for every `X`;
- there is a complex linear equivalence `T` from `M` to the finite vectors `V ⊓ Fn` of `V`
  that intertwines these three kinds of operators. Each intertwining property is written
  for a pair `x`, `x'` of elements of `M`: if `x' = R(k) x` then `T x' = R(k) (T x)`; if
  `x' = R(l) x` then `T x' = R(l) (T x)`; and if `x' = lieDerivative I π X x` then
  `T x' = lieDerivative I π X (T x)`. Since `M` is stable under the three kinds of
  operators, for every `x` in `M` the element `x' = R(k) x` (or `R(l) x`, or
  `lieDerivative I π X x`) lies in `M`, so each pair condition says that `T` commutes with
  the corresponding operator on all of `M`.

The second is the intersection with `Fn` of the supremum of all subspaces `Q` of
`L²([G])` that are irreducible closed invariant subspaces for `canonicalL2RightAction`,
satisfy `Q ≤ S`, and are unitarily equivalent to `V`: there is a linear isometric
equivalence `U : Q ≃ₗᵢ[ℂ] V` such that `U x' = R(a) (U x)` whenever `x`, `x'` lie in `Q`
and `x' = R(a) x` for some `a` in `G(𝔸_F)`. Since `Q` is invariant, this says that `U`
commutes with every `R(a)`.

Both suprema are the suprema of submodules, the spans of the unions, with no closure
taken. The second set is the set whose supremum is an isotypic component in
`Langlands.Analysis.UnitaryIsotypicHilbertSum`, restricted to subspaces of `S`.

## Source and derivation

Getz and Hahn, *An Introduction to Automorphic Representations* (2024), Theorem 9.7.3,
equations (9.40) and (9.42), printed pp. 265–266 (PDF pp. 277–278), restating Theorem 6.5.3,
printed p. 169 (PDF p. 183). For a cuspidal automorphic representation `π`, Getz and Hahn
define (printed p. 169) `A_cusp(π)` as the algebraic sum of all irreducible admissible
`(𝔤, K_∞) × G(𝔸_f)`-submodules of the cuspidal automorphic forms `A_cusp` that are
equivalent to `π`, and `L²_cusp(π)` as the `π`-isotypic subspace of `L²_cusp([G])`.
Equation (9.40) says `A_cusp(π) = L²_cusp(π)_fin`, the space of `K`-finite vectors in
`L²_cusp(π)`, and (9.42) says `A_cusp(π) = A_cusp ∩ L²_cusp(π)`.

The statement here is the `L²` orbit-smooth version of (9.40). The space of cuspidal
automorphic forms is replaced by the smooth finite vectors `S ⊓ Fn ⊓ smoothVectors I π` of
the cuspidal subspace of `L²([G])`, `𝔤` acts by the derivatives `lieDerivative I π X` of
orbit maps, and `π` is given as `V_fin` for an irreducible `V ≤ S`. Getz and Hahn's
automorphic forms are smooth functions (their Definition 6.3.3, printed p. 163, PDF p. 177),
on which `𝔤` acts by derivatives. A finite vector of `S` need not be smooth. For example,
let `G` be the norm-one torus of `ℚ(√2)` over `ℚ`, which has trivial `ℚ`-split centre and
no proper parabolic subgroup, so that every vector of `L²([G])` is cuspidal. At the
integral finite level the double coset of the finite identity is a circle, the quotient of
`G(ℝ) ≅ ℝ^×` by the norm-one units, and `G(ℝ)` acts on it by rotation; extend functions on
this circle by zero. In a `2π`-periodic angle coordinate `θ` on the circle, Fourier
coefficients `n⁻²` at `e^{inθ}` (`n ≥ 1`) give a finite vector whose orbit map is `C¹` but
not `C²`. The smoothness conjunct excludes such vectors, so that on every
`M` the operators `lieDerivative I π X` are genuine derivatives with genuine iterates. The
Library statement `Langlands.Global.AdelicL2FiniteVectorSmoothnessStatement` says that the
finite vectors of an irreducible closed invariant subspace are smooth; so the finite
vectors `V ⊓ Fn` on the other side of `T`, and the second space, consist of smooth vectors
as well.

The smooth finite vectors of `S` are not all classical cusp forms. Getz and Hahn's
Definition 6.3.3 also imposes moderate growth and `Z(𝔤)`-finiteness, and their functions
satisfy the finiteness convention of (6.1), printed p. 158 (PDF p. 172). In the torus
example above, the Lie algebra of `G(ℝ)` is one-dimensional and abelian, so the complex
universal enveloping algebra is its own centre, the polynomial algebra `ℂ[D]` in the
rotation derivative `D = d/dθ`. Fourier coefficients `2⁻ⁿ` at `e^{inθ}` (`n ≥ 1`) give a
smooth finite vector `φ`. For a polynomial `p`, the `n`-th Fourier coefficient of `p(D) φ`
is `p(in) 2⁻ⁿ`; a nonzero polynomial has only finitely many roots, so no nonzero element of
the centre annihilates `φ`, and `φ` is not `Z(𝔤)`-finite. The statement does
not identify smooth finite vectors with classical cusp forms. The Library statement
`GroupSchemeCanonicalCuspidalFiniteVectorComparisonStatement` makes a comparison of this
kind under its own hypotheses: for a finite orthogonal family of irreducible closed
invariant subspaces of `S`, and under its differential commutator hypothesis, it says that
on their algebraic sum the classes of classical cusp forms are exactly the finite vectors.
Its classical forms are continuous, smooth on each archimedean slice and fixed by one open
subgroup of `G(𝔸_f)`.

In the first supremum every `M` is isomorphic to `V_fin`, which Getz–Hahn Theorem 6.6.2,
printed p. 170 (PDF p. 184), shows to be irreducible; so it is the `V_fin`-isotypic part in
the sense of Getz and Hahn. The second set is restricted to subspaces of `S` because
`L²_cusp(π)` is an isotypic subspace of the cuspidal spectrum `L²_cusp([G])`; the residual
spectrum is not part of it.

Getz and Hahn's proof, printed pp. 265–266 (PDF pp. 277–278), runs as follows. A submodule
`W` of `A_cusp` equivalent to `π` has a nonzero projection to some summand `L²_cusp(σ)` of
the discrete decomposition of `L²_cusp([G])` (their Corollary 9.1.3); by Theorem 6.6.4 the
isomorphism types of a discrete cuspidal representation and of its finite vectors
determine each other, so `σ = π` and `W ≤ L²_cusp(π)`. This gives (9.42), and with it the
inclusion of `A_cusp(π)` in `L²_cusp(π)_fin`. For the inclusion of `L²_cusp(π)_fin` in
`A_cusp(π)`, Corollary 9.1.3 makes `L²_cusp(π)` a finite direct sum of irreducible
representations isomorphic to `π`, and the proof of Theorem 6.6.4 then shows that the
vectors of `L²_cusp(π)_fin` are automorphic forms. For each such vector `φ`, Lemma 9.7.2
gives a smooth compactly supported `f` with `π(f) φ = φ`, and Lemma 9.2.3 then shows that
`φ` is cuspidal in the sense of their Definition 6.5.1. In the statement here the second
space consists of finite vectors of `S` by definition, and the first space is a sum of
modules of smooth finite vectors of `S`; the steps establishing automorphy and pointwise
cuspidality have no counterpart in it.

Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
