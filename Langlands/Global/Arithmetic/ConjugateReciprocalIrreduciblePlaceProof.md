# A place forcing irreducibility of conjugate-reciprocal polynomials

The module `Langlands.Global.Arithmetic.ConjugateReciprocalIrreduciblePlaceProof` contains
`Langlands.Global.conjugateReciprocalIrreduciblePlace`, which proves
`Langlands.Global.ConjugateReciprocalIrreduciblePlaceStatement.{u}` for every universe `u`.
The hypotheses are a separable quadratic extension `E/F` of a number field with conjugation `e ↦ ē`
(`conjugation F E`), `z ∈ E` with `z z̄ = 1`, `n > 0`, an `F`-basis `b` of `E` and a finite
set `S` of places of `F`. The place produced is a finite place `v = Sum.inr p`, whose
completion `placeCompletion F v` is `FiniteCompletion F p`, written `F_p` below.

## Mathematical source and route

Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), source
`platonov-rapinchuk-1994-algebraic-groups-number-theory`, proof of Theorem 6.28, printed
pp. 365–366 (PDF pp. 375–376), use two auxiliary places to make `L[t]/(f)` a field. The Lean
proof uses a single finite place `p` at which `E` embeds into `F_p` and `z` becomes an `n`-th
power. At such a place `F_p ⊗[F] E ≅ F_p × F_p`, and a conjugate-reciprocal polynomial is
determined by its first component, which may be any monic polynomial of degree `n` with
constant term `(-1)ⁿ ι(z)`. Choosing it irreducible and using that nearby monic polynomials
stay irreducible gives the open condition. Membership in the open set forces irreducibility
for every monic global polynomial `g` of degree `n`, including those that satisfy
`g_{n-i} = (-1)ⁿ z ḡ_i`.

## The Lean proof

**The place (`exists_algHom_finiteCompletion`, `exists_finitePlace_root`).** For a finite
Galois extension `M/F` of number fields and a finite set of finite places,
`exists_algHom_finiteCompletion` applies `Langlands.Global.chebotarevPrimeRealizationStatement`
to the identity automorphism. It gives a finite place `p` outside the set and an unramified
prime `q` of `M` above `p` with identity arithmetic Frobenius. The Frobenius automorphism of
the residue extension is then the identity, so the inertia degree, which is its order, is
one. The ramification index is one because `q` is unramified. By
`Langlands.Global.AdelicFunctoriality.localDegree_eq`
the local degree `[M_q : F_p]` is their product, hence `F_p → M_q` is an isomorphism
(the private lemma `localDegree_eq_one_of_identity_frobenius`, which repeats the argument of
the private lemma of the same name in `Langlands.TraceFormula.CyclicFieldGlobalizationProof`).
Composing `M → F_p ⊗[F] M`, the coordinate of
`Langlands.Global.AdelicFunctoriality.finiteTensorMap` at `q` and the inverse isomorphism
`M_q ≅ F_p` gives an `F`-algebra map `M → F_p`.

`exists_finitePlace_root` takes `L` the splitting field of `Xⁿ - z` over `E`, a root `w ∈ L`
of `Xⁿ - z`, and `M` the normal closure of `L/F` inside an algebraic closure of `L`
(`IntermediateField.normalClosure`); `M` is a number field, Galois over `F` since `F` has
characteristic zero. An `F`-algebra map `ψ : M → F_p` from the previous step gives
`ι = ψ|_E : E → F_p` and `t = ψ(w)` with `tⁿ = ι(z)`. In the main theorem the finite set is
the set of finite places `p` with `Sum.inr p ∈ S`, so `v = Sum.inr p ∉ S`. Since `z ≠ 0`,
also `t ≠ 0`.

**An irreducible polynomial with constant term `(-1)ⁿ tⁿ`
(`exists_irreducible_coeff_zero`).** For `n = 1` this is `X - t`. For `n ≥ 2` let `π` be a
uniformizer of the discrete valuation ring `p.adicCompletionIntegers F` and
`η = Xⁿ + π X + π`. It is Eisenstein at the maximal ideal (`Polynomial.IsEisensteinAt`), hence
irreducible over the integers of `F_p` and, by Gauss's lemma
(`Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map`), over `F_p`. Its value at
`-1` is `(-1)ⁿ`. The polynomial `φ = tⁿ · η(t⁻¹ X - 1)` is the image of `η` under the
automorphism `Polynomial.algEquivCMulXAddC t⁻¹ (-1)` of `F_p[X]`, multiplied by the unit `tⁿ`,
so it is irreducible. It is monic of degree `n` with `φ(0) = tⁿ η(-1) = (-1)ⁿ tⁿ = (-1)ⁿ ι(z)`.

**The open condition over `F_p` (`exists_irreducible_open`).** With the norm of
`Valued.toNontriviallyNormedField`, whose uniform structure is that of the valued field,
`Langlands.Global.FieldRealization.irreducibleCoefficientNeighborhood_nonarchimedean` gives
`ε > 0` such that every monic `g` of degree `n` with `‖g_i - φ_i‖ < ε` for all `i` is
irreducible. The set `V` of `x : Fin n → F_p` with `‖x i - φ_i‖ < ε` for all `i` is open and
contains the lower coefficients of `φ`. For monic `g` of degree `n` the coefficients of `Xⁿ`
and higher powers agree with those of `φ`, so lower coefficients in `V` force irreducibility.

**The splitting `K ⊗[F] E ≅ K × K` (`splitMap`, `splitMap_bijective`, `splitMap_conj`).**
For a field `K` over `F` and `ι : E →ₐ[F] K`, `splitMap ι` is the `K`-algebra map
`a ⊗ e ↦ (a ι(e), a ι(ē))`. The nonidentity conjugation gives `θ` with `θ̄ ≠ θ`. With
`δ = ι(θ) - ι(θ̄) ≠ 0`, the element `δ⁻¹ ⊗ θ - δ⁻¹ ι(θ̄) ⊗ 1` maps to `(1, 0)`, which
generates `K × K` as a `K`-algebra. Both sides have dimension two over `K`, using
`Algebra.TensorProduct.basis K b` on the tensor product, so the surjective map is bijective.
It carries
`c_v = Algebra.TensorProduct.map (AlgHom.id K K) (conjugation F E).toAlgHom` to the exchange of
the two coordinates, checked on pure tensors since the conjugation is an involution.

**Local assembly (`exists_local_conjugateReciprocal`).** This works over any topological field
`K` with an embedding `ι`, a monic `φ` of natural degree `n` with `φ(0) = (-1)ⁿ ι(z)`, and an
open `V` as above. Let `φ* = (-1)ⁿ ι(z̄) · reflect n φ`, so `φ*_i = (-1)ⁿ ι(z̄) φ_{n-i}` for
`i ≤ n` and `φ*_i = 0` for `i > n`. Since `ι(z) ι(z̄) = ι(z z̄) = 1`, `φ*_n = 1`. The
polynomial `f` over `K ⊗[F] E` has coefficients `f_i = splitMap⁻¹(φ_i, φ*_i)`. It is monic of
natural degree `n` (`f_n = 1` and `f_i = 0` for `i > n`, read off through the bijection). The
relation `f_{n-i} = (-1)ⁿ (1 ⊗ z) c_v(f_i)` for `i ≤ n` holds because its image under
`splitMap ι` is the pair of identities `φ_{n-i} = (-1)ⁿ ι(z) φ*_i` and
`φ*_{n-i} = (-1)ⁿ ι(z̄) φ_i`, both consequences of `ι(z) ι(z̄) = 1` and `((-1)ⁿ)² = 1`.

The open set is `U = {x | (i ↦ Σ_j x i j ι(b j)) ∈ V}`, open since this map is continuous.
For `y ∈ K ⊗[F] E`, writing `y` in the basis `1 ⊗ b j` shows
`Σ_j (Algebra.TensorProduct.basis K b).repr y j · ι(b j)` is the first coordinate of
`splitMap ι y`. For `y = f_i` this is `φ_i`, so the coordinates of `f` lie in `U`. For
`y = 1 ⊗ g_i` with `g ∈ E[X]` it is `ι(g_i)`, so the coordinates of `g` lie in `U` exactly
when the lower coefficients of `g.map ι` lie in `V`. For monic `g` of natural degree `n`,
`g.map ι` is then irreducible over `K`, and `g` is irreducible over `E` because a monic
polynomial whose image under an injective ring map is irreducible is irreducible
(`Polynomial.IsPrimitive.irreducible_of_irreducible_map_of_injective`).

**Main theorem.** `conjugateReciprocalIrreduciblePlace` combines these steps with
`K = FiniteCompletion F p`, whose topology is that of `placeCompletion F (Sum.inr p)`.
