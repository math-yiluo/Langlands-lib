# Real and complex Weyl parameters

Module `Langlands.Global.LocalWavePacketMainTermWeylSets`, namespace
`Langlands.Global.AdelicGroupPoints`. For a Weyl conjugation `(w, c)` with Levi inclusion
`l : M → P`, conjugation map `c : M' → M`, and retraction `π' : Q → M'`,
`weylParameter l c π'` is the map `λ ↦ wλ` on `X^*(P) ⊗ ℂ` and
`realWeylParameter l c π'` the map `μ ↦ wμ` on `X^*(P) ⊗ ℝ`; both are given on pure tensors by
`χ ↦ χ ∘ l ∘ c ∘ π'` (module `Langlands.Global.AdelicInducedInnerProduct`).

## Results

- `weylParameter_parameterConj`: `w(λ̄) = conj(wλ)`. It holds on pure tensors by definition and
  extends by additivity.
- `realWeylParameter_eq_of_weylParameter_eq`: two Weyl conjugations with the same complex
  parameter map have the same real parameter map (compare both after `imaginaryParameter`,
  using `weylParameter_imaginaryParameter` and `imaginaryParameter_injective` of the modules
  `Langlands.Global.AdelicImaginaryIntertwiningProperties` and
  `Langlands.Global.AdelicSymmetricFamilyDensity`).
- `weylParameter_id` and `realWeylParameter_id_of_rationalLevi` give the identity parameter
  maps for `c = 𝟙 M` with a rational Levi subgroup `l` and retraction `π`. A character `χ` of `P` and `χ ∘ l ∘ π`
  have the same restriction to `M` because `l ≫ π = 𝟙`, and restriction to a rational Levi is
  injective (`IsRationalLeviSubgroup.characterRestrict_bijective`, module
  `Langlands.Global.AdelicWeylParameterEquivalence`); this is the argument of
  `weylParameter_retraction_eq`.
- `weylParameter_eq_of_realWeylParameter_eq`: conversely, the real parameter map determines the
  complex one. Every pure tensor is `s ⊗ χ = (−i s) · i(1 ⊗ χ)`, so the complex parameters are
  spanned over `ℂ` by the parameters `iμ`, `μ` real, on which `weylParameter_imaginaryParameter`
  expresses the complex map through the real one.
- `realWeylParameter_comp_eq_id`: an identity `w₂ ∘ w₁ = 1` of complex parameter maps gives the
  same identity of real parameter maps (again through `imaginaryParameter`).
- `IsWeylConjugation.exists_weylParameter_inverse`: for a Weyl conjugation `(w, c)` between
  rational Levi subgroups with retractions `π`, `π'`, the inverse conjugation `(w⁻¹, c')` of
  `IsWeylConjugation.exists_symm` gives a two-sided inverse `weylParameter l' c' π` of
  `weylParameter l c π'`. Proof: `weylParameter_comp` turns each composition into the parameter
  map of `c' ≫ c = 𝟙` (resp. `c ≫ c' = 𝟙`), which is the identity by `weylParameter_id`.
- `IsWeylConjugation.exists_realWeylParameter_linearEquiv` transfers both inverse equations
  to the real parameters and constructs the resulting linear equivalence.
- `IsWeylConjugation.exists_parameter_transition` applies the inverse of the first Weyl
  transport and then the second to obtain the transport between two conjugate Levi
  subgroups. Composing that transport with the first recovers the second on the complex
  parameters.
- `exists_equiv_comp_eq`: let `f tw` (`tw ∈ Ω`) and `g t'` (`t' ∈ Ω'`) be injectively indexed
  families of linear maps `A → B` and `B → C`, every `f tw` surjective and every `g t'`
  injective, and let `x : A → C`. If each `f tw` has some `g t'` with `g t' ∘ f tw = x` and each
  `g t'` has some `f tw` with this property, then there is a bijection `e : Ω ≃ Ω'` with
  `g (e tw) ∘ f tw = x`. Proof: choose `t'` for each `tw`; injectivity of the choice follows from
  injectivity of `g t'` and of `f`, surjectivity from surjectivity of `f tw` and injectivity of
  `g`. Applied with `f = Ω(P, P')`, `g = Ω(P', S)` and `x ∈ Ω(P, S)`, it matches the pairs
  `(t, t')` of the main term with the elements of `Ω(P, P')`.
- `realWeylParameter_comp_eq`: more generally, any equality of a complex Weyl parameter map
  with a composite of two such maps implies the same equality on the real parameters.
- `exists_equiv_weylParameter_comp_eq`: for a fixed map \(t\in\Omega(P,S)\), composition and
  inversion of Weyl conjugations supply both existence conditions of `exists_equiv_comp_eq`.
  The resulting bijection \(s\mapsto t'\) from \(\Omega(P,P')\) to \(\Omega(P',S)\) satisfies
  \(t'\circ s=t\) on the complex parameters. This gives a reindexing of each finite sum in
  (18) for fixed \(S,t\), as in Arthur 1982, §1, pp. 1295–1296.

These identities let the real Weyl sets of `StandardChamberParametrizationStatement` be matched
with the complex representatives of `WavePacketMainTermLimitStatement`.
