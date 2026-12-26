# Proof of the real pairing on almost compact tests

The module `Langlands.Stabilization.Local.WeightedReal.RealCutoffPairingProof`
proves `RealCutoffPairingStatement` of the module `RealCutoffPairing` as the
theorem `realCutoffPairing`. It imports the theorem `realOrbitalPairing`
(module `RealOrbitalPairingProof`, the pairing `Φ` of
`RealOrbitalPairingStatement` on compactly supported tests) and the theorem
`orbitalCutoff` (module `OrbitalCutoffProof`, the extension of
`OrbitalCutoffStatement` at fixed Haar coordinates).

Notation: `O_t` is the orbital form of an orbital datum `t` with point `p`,
`K(y) = H(D.point y)` is the height on `M(ℝ)`, `incl` is
`includeCompactTest`, the inclusion of the compactly supported tests into
`C_ac^∞(G(ℝ))`, and `(b ∘ H) f` is `cutoffFamily V (Fin n → ℝ) H f b`.

## Local instances

The module enables locally the Borel measurable structure on left quotients
of a topological group by a subgroup (`TwistedSpace.quotientMeasurableSpace`
and `TwistedSpace.quotientBorelSpace`), and the instance
`realPointsLocallyCompact` of the module `RealOrbitalPairing`, which makes the
real points of an affine group scheme over `ℝ` that is locally of finite type
a locally compact space. The local instance `realPointsT2` from
[RealOrbitalPairingProof](RealOrbitalPairingProof.md) gives
Hausdorffness of the real points of an affine group scheme over `ℝ`
(`rationalPoint_t2Space`); this needs no finiteness condition. The theorem
`realCutoffPairing` assumes `G` and `M` affine and locally of finite type
over `ℝ`, so both instances apply to `G(ℝ)` and `M(ℝ)`.

## Slices

`tensorSlice P l m` is the bilinear map `δ ↦ (f ↦ P(δ ⊗ l)(f ⊗ m))`
obtained from a pairing `P` of tensor products by fixing the second factors
`l` and `m`; `tensorSlice_apply` is its defining equation (`rfl`).

## Assembly over the Haar lines

`haarLine_assemble` is a statement about abstract spaces. Let `H₁`, `H₂` be
locally compact groups with Haar measures `μ₁`, `μ₂`, let
`Φ : Δ ⊗ Mes(H₁)* → (T ⊗ Mes(H₂) → ℂ)` be bilinear, `incl : T → A` linear
into a topological vector space `A`, `cut : A → B → T` any map and `P` a
relation between `Δ` and `B`. Suppose that for every `l ∈ Mes(H₁)*` and
`m ∈ Mes(H₂)` the slice `tensorSlice Φ l m` has exactly one extension
`L : Δ → (A → ℂ)` such that each `L δ` is continuous,
`L δ ∘ incl = (tensorSlice Φ l m) δ`, and
`L δ f = (tensorSlice Φ l m) δ (cut f b)` whenever `P δ b`. Then there is
exactly one `Ψ : Δ ⊗ Mes(H₁)* → (A ⊗ Mes(H₂) → ℂ)` such that
`f ↦ Ψ(δ ⊗ l)(f ⊗ m)` is continuous, `Ψ(δ ⊗ l)(incl g ⊗ m) = Φ(δ ⊗ l)(g ⊗ m)`,
and `Ψ(δ ⊗ l)(f ⊗ m) = Ψ(δ ⊗ l)(incl (cut f b) ⊗ m)` whenever `P δ b`.

Proof. Let `L₀` be the extension of the slice at `l₀ = dualVec μ₁` and
`m₀ = vec μ₂`, and set
`Ψ(x)(y) = L₀(distCoord μ₁ x)(testCoord μ₂ y)`. On pure tensors
`Ψ(δ ⊗ l)(f ⊗ m) = l(vec μ₁) · coord μ₂(m) · L₀ δ f`
(`distCoord_tmul`, `testCoord_tmul`). Writing `l = c · l₀` and `m = c' · m₀`
(`exists_smul_dualVec_eq`, `exists_smul_vec_eq`) gives the same law for `Φ`:
`Φ(δ ⊗ l)(g ⊗ m) = l(vec μ₁) · coord μ₂(m) · Φ(δ ⊗ l₀)(g ⊗ m₀)`. With
`L₀ δ (incl g) = Φ(δ ⊗ l₀)(g ⊗ m₀)` this gives the restriction to `Φ`;
continuity is that of `L₀ δ` times constants; the cutoff law follows from
`L₀ δ f = Φ(δ ⊗ l₀)(cut f b ⊗ m₀) = L₀ δ (incl (cut f b))`. For uniqueness, the
slices `tensorSlice Ψ' l m` of any `Ψ'` with the three properties are
extensions of `tensorSlice Φ l m` in the above sense: continuity and
restriction are the first two properties, and the cutoff law is the third
followed by the second. By the uniqueness of the extension two such `Ψ'`
have equal slices at every `l` and `m`, hence agree on pure tensors and are
equal (`TensorProduct.ext'`).

## The main theorem

`realCutoffPairing` introduces the hypotheses of the statement and takes the
pairing `Φ` with its uniqueness from `realOrbitalPairing`.

- Multiplier law of the orbital forms: the first part of the third clause of
  `OrbitalHeightStatement` gives `O_t((b ∘ K) f) = b(K(p)) O_t(f)`.
- Slices at orbital forms: writing `l = c · dualVec(t.dg)` and
  `m = c' · vec(haar)`, the value of `Φ` on orbital forms gives
  `tensorSlice Φ l m (O_t)(f) = c c' · weightedJ X w p haar dh f` for all
  compactly supported `f`.
- Continuity: `PerturbationContinuityStatement`, applied to the family
  `(X.correction p).mwFamily` with the limits provided by
  `ModifiedConvergence`, gives the continuity of `weightedJ X w p haar dh`,
  hence of each slice at `O_t`.
- Multiplier law of the slices: by the second part of the third clause of
  `OrbitalHeightStatement` (multiplication of `weightedJ` by `b(K(p))`),
  together with the convergence of `ModifiedConvergence`, the slices at `O_t`
  are multiplied by `b(K(p))` under `f ↦ (b ∘ H) f`.

These are the two hypotheses of `OrbitalCutoffStatement` for
`Y = M(ℝ)`, `X = G(ℝ)`, `A = ℝⁿ`, `h(t) = K(p)` and `J = tensorSlice Φ l m`,
so `orbitalCutoff` gives, for each `l` and `m`, the finiteness of every
`K(orbitalTestSupport δ)` and the unique extension of the slice.
`haarLine_assemble`, with `incl`, `cut f b = (b ∘ H) f` and `P δ b` the
condition that `b = 1` near each point of `K(orbitalTestSupport δ)`, yields
the unique `Ψ` with the continuity, restriction and cutoff properties. Its
value on `O_t ⊗ dualVec(t.dg)` and `incl f ⊗ vec(dg)` is
`Φ(O_t ⊗ dualVec(t.dg))(f ⊗ vec(dg)) = weightedJ X w p dg dh f`, which is the
second clause of the statement. Conversely, any `Ψ'` with the statement's
second clause satisfies `Ψ'(δ ⊗ l)(incl g ⊗ m) = Φ(δ ⊗ l)(g ⊗ m)`: the
composite of `Ψ'` with `incl ⊗ id` takes the values of `weightedJ` on
orbital forms, so it equals `Φ` by the uniqueness in `realOrbitalPairing`.
Hence the uniqueness of `haarLine_assemble` gives the uniqueness in the
statement.
