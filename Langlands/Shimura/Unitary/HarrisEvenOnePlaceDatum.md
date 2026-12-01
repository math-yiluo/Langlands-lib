# Proof: the one-place division datum over an even-degree totally real field

The module `Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatum` proves
`HarrisEvenOnePlaceDatumStatement`, defined in the module
`Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement`, as the theorem
`Langlands.Shimura.FiniteUnitary.harrisEvenOnePlaceDatum`. The statement has no
universe parameters (the CM field `E` lives in `Type`). No hypothesis is added to it.

The proof assembles four theorems of the Library; the page
`HarrisEvenOnePlaceDatumStatement.md` lists the sources (Clozel 1991, Proposition 2.3
and its remark; Harris 1997, §§1–2) and explains how the statement combines them. The
numbering of the clauses below is that page's.

## Setting

Let `E` be a CM field with intermediate fields `E₀` (totally real, of even degree over
`ℚ`) and `K₀` (totally complex, of degree two over `ℚ`) with `E₀ ⊔ K₀ = ⊤`, let
`r ≥ 1`, and let `v` be a finite place of `E` whose residue characteristic splits in
`K₀` (`Harris.IsSplitImaginaryQuadratic`). Write `v₀ = v.under (𝓞 E₀)`, `n = r + 1` and
`v̄ = Harris.conjPlace E v`.

## The split centre and the places above `v₀`

`harrisCMCompositeSplitCenter` (module
`Langlands.Shimura.Unitary.HarrisCMCompositeSplitCenterProof`) gives
`IsQuadraticExtension E₀ E`, that `v` and `v̄` lie above `v₀`, a
`SplitPlaceIdentification E₀ E v₀` (so `IsSplitPlace E₀ E v₀`), the inequality
`v ≠ v̄`, and that every place of `E` above `v₀` is `v` or `v̄`. These are clause 5 and
the first part of clause 4.

`IsQuadraticExtension ℚ K₀` is the hypothesis `[K₀ : ℚ] = 2`. `IsCMField K₀` is
Mathlib's `IsCMField.ofCMExtension ℚ K₀`: `K₀` is totally complex and quadratic over the
totally real field `ℚ`.

## Clozel's algebra

`clozelOnePlaceExistence` (module `Langlands.Shimura.Unitary.ClozelOnePlaceExistence`)
is applied to the totally real field `E₀`, the CM field `E`, the rank `n` and the place
`v₀`. Its hypotheses: `1 < n` since `r ≥ 1`; `v₀` is split, from the previous step;
and its parity condition `Odd n ∨ 4 ∣ n ∨ (Even n ∧ Even [E₀ : ℚ])`, which holds
because `n` is odd or `n` is even and `[E₀ : ℚ]` is even by hypothesis. It returns a
ring `A : Type` with an `E₀`-algebra structure, an `E`-algebra structure, the scalar
tower `E₀ → E → A`, and `D : CentralSimpleUnitaryData E₀ E A n` with:

- `D.IsDivision` (clause 1);
- Harris's signature `HasHarrisSignature`: a real place `τ₁` of `E₀` at which the
  Hermitian form has signature `(n − 1, 1)`, and signature `(n, 0)` at every other real
  place. In the Lean predicate `HasSignature σ τ n r` (module
  `Langlands.Shimura.Unitary.Signature`) the last two arguments are the matrix size `n`
  and the number `r` of positive diagonal entries, so the signature is `(r, n − r)`;
  `HasHarrisSignature` asks for `HasSignature σ τ₁ n (n − 1)` and `HasSignature σ τ n n`
  for `τ ≠ τ₁`;
- `IsDivisionAbove v₀` and `IsQuasiSplitAt` at every finite place of `E₀` other than
  `v₀` (the rest of clause 4).

The statement uses on `A` the `E₀`-algebra structure restricted from the `E`-algebra
structure (Mathlib's instance for an intermediate field,
`IntermediateField.instAlgebraSubtypeMem`). `algebra_eq_restrict` proves that an
`E₀`-algebra structure forming a scalar tower with the `E`-algebra structure is this
restriction: by `Algebra.algebra_ext` it suffices to compare the algebra maps, and the
tower gives `algebraMap E₀ A x = algebraMap E A x`. The proof substitutes this equality,
so `D` and all of Clozel's conclusions are stated for the restricted structure.

## The rational structure

The `ℚ`-algebra structure on `A` is `Algebra.compHom A (algebraMap ℚ E)`, the
structure through `E`. Instance search supplies the scalar towers `ℚ → E₀ → A` and
`ℚ → E → A` (Mathlib's `IsScalarTower.rat` gives every scalar tower over `ℚ`).
`A` is finite over `ℚ` by `Module.Finite.trans`: it is finite over `E` (`D.finite`),
and `E` is finite over `ℚ`.

## The embedding, the charts and the reflex field

`exists_complexEmbedding_comp_eq_ofReal` gives, for an algebraic extension `L/F` and
a real embedding `τ` of `F`, a complex embedding `e` of `L` with `e|_F = τ`: make `ℂ`
an `F`-algebra through `τ` and take Mathlib's `IsAlgClosed.lift`. Applied to `E/E₀`
and `τ₁`, it gives `e : E →+* ℂ`, and `realPlaceBelow_eq_iff` (module
`Langlands.Shimura.Unitary.Reflex`) gives `realPlaceBelow E₀ e = τ₁`.

`Langlands.Shimura.harrisReflexAtEmbedding` (module
`Langlands.Shimura.Unitary.HarrisReflexAtEmbeddingProof`) at `E₀`, `E`, `K₀`, the
inclusion `algebraMap K₀ E`, `e`, `n`, `A` and `D` takes the even degree of `E₀` and the
signatures at `realPlaceBelow E₀ e = τ₁` and at the other real places. It returns charts
`C` for the section `harrisCMSection E₀ (algebraMap K₀ E) (e.comp (algebraMap K₀ E))`
with `C.distinguished = realPlaceBelow E₀ e`, `C.distinguishedEmbedding = e` and
`D.realReflexField C = e(E)` (clause 2).

Clause 3 is `exists_realEmbedding_ne_of_even_finrank` of the same module: a totally real
field of even, hence positive, degree has at least two real embeddings.

## Completions of `A`

At `v` and at `v̄`, which lie above `v₀`, the completed algebra is a division algebra by
`IsDivisionAbove v₀`. Let `p` be a finite place of `E` other than `v` and `v̄`, and
`u = p.under (𝓞 E₀)`, so that `p` lies above `u`. If `u = v₀`, then `p` lies above
`v₀` and is `v` or `v̄`, which is excluded. Otherwise `D` is quasi-split at `u`, and
`quasiSplitIsSplitAt` (module `Langlands.Shimura.Unitary.QuasiSplitIsSplitAt`) gives
`E_p ⊗_E A ≅ M_n(E_p)`. This is clause 6.
