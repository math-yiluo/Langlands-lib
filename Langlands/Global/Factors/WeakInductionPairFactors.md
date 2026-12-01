# Degree-one places of the field factors of `E' ⊗_E E'`

Module `Langlands.Global.Factors.WeakInductionPairFactors`, namespace
`Langlands.Global.DegreeOnePairs`. It holds the algebraic input of
`Langlands.Global.WeakInductionPairLog.weakInductionTwistedPairLogLimit`. At almost every finite
place `v` of `E`, the pairs of degree-one places of `E'` above `v` correspond to the degree-one
places above `v` of the field factors of `E' ⊗_E E'`.

## Results

Let `E'/E` be an extension of number fields.

- **Degree-one places and residue maps** (section `Residue`, for any extension `K/F` of number
  fields and a height-one prime `v` of `𝓞_F`). `kernelPlace φ` is the kernel of an
  `𝓞_F`-algebra map `φ : 𝓞_K → 𝓞_F / v`, a place of `K` above `v` of inertia degree one
  (`kernelPlace_liesOver`, `kernelPlace_inertiaDeg`). Two such maps with the same kernel are
  equal (`algHom_eq_of_ker_eq`). Conversely, a place `u` above `v` of inertia degree one gives
  `placeHom`: reduction modulo `u` followed by the inverse of the isomorphism
  `𝓞_F / v ≅ 𝓞_K / u` (`bijective_algebraMap_residue`). `degreeOneEquiv` is the resulting
  bijection between the algebra maps `𝓞_K → 𝓞_F / v` and the places above `v` of inertia degree
  one.
- **Restriction along a map with a conductor** (`bijective_comp_of_conductor`). Let `τ : C → D`
  be an injective algebra map and `c ∈ C` with `τ(c) D ⊆ τ(C)`. Suppose no algebra map from `C`
  to a field `κ` vanishes at `c`. Then restriction along `τ` is a bijection from the algebra maps
  `D → κ` to the algebra maps `C → κ`.
- **Maps out of products and tensor products.** An algebra map from a finite product of rings to
  a field factors through exactly one coordinate (`bijective_comp_evalAlgHom`). Algebra maps out
  of `A ⊗_R B` are pairs of algebra maps out of `A` and `B` (`bijective_comp_include`).
- **The field factors.** `E' ⊗_E E'` is reduced, because `E'/E` is separable
  (`isReduced_tensorSquare`), and Artinian (`isArtinianRing_tensorSquare`). Its maximal ideals
  `I` (`FactorIndex E E'`, a finite type) give the number fields `K_I = Factor E E' I`, and
  `toFactors : E' ⊗_E E' → ∏_I K_I` is bijective (`toFactors_bijective`). The two embeddings
  `inl I`, `inr I : E' →ₐ[E] K_I` are `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b`.
- **Integral structure.** `tau : 𝓞_E' ⊗_{𝓞_E} 𝓞_E' → ∏_I 𝓞_{K_I}` is injective
  (`tau_injective`). The natural map `𝓞_E' ⊗_{𝓞_E} 𝓞_E' → E' ⊗_E E'` is injective, since
  `𝓞_E'` is flat over the Dedekind domain `𝓞_E` (`integralTensorMap_injective`). Every element
  of a number field has a nonzero integer multiple in its ring of integers
  (`exists_intCast_mul_eq`). Hence `exists_conductor`: there is a nonzero integer `d` with
  `d · ∏_I 𝓞_{K_I}` contained in the image of `tau`.
- **The correspondence** (`bijective_pairHom`, `placePairEquiv`). Let `v` be a place of `E` not
  containing `d`. Then the image of `d` in the field `𝓞_E / v` is nonzero. Combining the three
  bijections above gives a bijection `φ ↦ (φ ∘ inl, φ ∘ inr)`. It goes from the pairs `(I, φ)`
  with `φ : 𝓞_{K_I} → 𝓞_E / v` to the pairs of algebra maps `𝓞_E' → 𝓞_E / v`. Composed with
  `degreeOneEquiv` on both sides, it becomes `placePairEquiv`. This is a bijection between the
  pairs `(I, u)`, with `u` a place of `K_I` above `v` of inertia degree one over `E`, and the
  pairs `(w₁, w₂)` of places of `E'` above `v` of inertia degree one. The places `w₁` and `w₂`
  are the restrictions of `u` along `inl I` and `inr I`
  (`placePairEquiv_fst_asIdeal`, `placePairEquiv_snd_asIdeal`).

## Mathematical origin

These are standard facts of algebraic number theory. The decomposition of a separable étale
algebra into a product of fields and its use to describe the places of a compositum are classical.
The module proves only what the limit theorem needs: the correspondence of the degree-one places
above `v`, for `v` outside the finite set of places containing `d`. The module does not identify
the fields `K_I` with the composita `E' · τ(E')` in a normal closure.
