# Coordinates of a split place

The module `Langlands.BaseChange.SplitPlaceCoordinates` defines the proposition
`SplitPlaceCoordinatesStatement.{u, v}` and proves it (`splitPlaceCoordinates`). It also defines the
representation isomorphism `splitPlaceTensorEquiv`. Together they identify the local factor of a
cuspidal representation at a place `p`, given as a tensor product over the places `w` of `L` above
`p`, with a tensor product read through the coordinates of a splitting `K_p ⊗_K L ≃ K_p^l`. This
coordinate form lets one apply split-place tensor-product test functions to the local
representation indexed by the places above `p`.

## Notation

- `K : Type u` and `L : Type v` are number fields with `[Algebra K L]`, `p : FinitePlace K` a
  finite place, `K_p = p.adicCompletion K`.
- `FinitePlacesAbove L p` is the finite type of places `w` of `L` above `p`, and `L_w` is
  `w.1.adicCompletion L`, a field and a `K_p`-algebra.
- `finiteTensorMap p : K_p ⊗_K L →ₐ[K_p] ∏_{w | p} L_w` is the canonical map `x ⊗ y ↦ (x y)_w`
  (module `Langlands.Global.AdelicFunctoriality.Norm`). It is bijective
  (`(completedTensorComparison K L).1 p`).
- `TraceFormula.tensorPullbackRepresentation n h ρ` (module
  `Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement`) is the representation
  `g ↦ ⨂ⱼ ρⱼ(hⱼ(g))` of `GL_n(A)` on `⨂ⱼ Vⱼ`, for ring maps `hⱼ : A → Bⱼ` and representations `ρⱼ`
  of `GL_n(Bⱼ)`.

## Statement

`SplitPlaceCoordinatesStatement.{u, v}`: for all `K`, `L`, `p`, `l` and every `K_p`-algebra
isomorphism `e : K_p ⊗_K L ≃ₐ[K_p] (Fin l → K_p)`, there is a bijection
`c : Fin l ≃ FinitePlacesAbove L p` such that

`finiteTensorMap p x (c i) = algebraMap K_p L_{c i} (e x i)`

for every `x ∈ K_p ⊗_K L` and every `i`. In words, the `c i`-component of the canonical map is the
`i`-th coordinate of `e`, followed by the inclusion `K_p → L_{c i}`.

When `IsCyclicShiftSplit K L K_p σ l` holds (module
`Langlands.TraceFormula.CyclicFieldGlobalizationStatement`), it supplies such an `e`. The Library
theorem `completionMap_bijective_of_cyclicShiftSplit` then shows that every inclusion `K_p → L_w` is
bijective.

## The representation isomorphism

`splitPlaceTensorEquiv p e c hc π` takes `c` and the identity `hc` of the statement, and
representations `π_w` of `GL_n(L_w)` on spaces `V w`. It is an isomorphism (`Representation.Equiv`)
between two representations of `GL_n(K_p ⊗_K L)`:

- the tensor product `⨂_{w | p} π_w`, read through the components
  `(Pi.evalRingHom _ w).comp (finiteTensorMap p)`;
- the tensor product `⨂ᵢ π_{c i} ∘ GL_n(K_p → L_{c i})`, read through the coordinates
  `(Pi.evalRingHom _ i).comp e` of `e`.

Its underlying linear isomorphism is the reindexing `PiTensorProduct.reindex ℂ V c.symm` of the
tensor factors along `c` (`splitPlaceTensorEquiv_toLinearEquiv`). The construction makes no
admissibility assumption on the `π_w`, and the module proves no trace identity. One consequence is
available from the Library, under extra hypotheses. Suppose both tensor representations are
admissible, fix one left-invariant Haar measure on `GL_n(K_p ⊗_K L)` (finite on compacts) and a
test function. Then the twisted trace of a σ-intertwiner `A` of the first representation equals
that of its transport `SigmaIntertwiner.transport A (splitPlaceTensorEquiv …)` for the same measure
and test function. This follows from `twistedDistribution_eq_of_equivalent` and
`SigmaIntertwiner.transport_toLinearMap` (module `Langlands.BaseChange.SigmaLiftTransport`), whose
local topological hypotheses on the group must also hold.

## Proofs

- `exists_equiv_of_algEquiv_pi_fields`: let `g : A^ι ≃ₐ[A] ∏ⱼ Bⱼ` be an algebra isomorphism onto a
  finite product of fields `Bⱼ` over a field `A`. Then there is a bijection `c : ι ≃ J` with
  `g(x)_{c i} = algebraMap A B_{c i} (xᵢ)`. Proof:
  - The idempotents `δᵢ = Pi.single i 1` sum to `1`. So for each `j` some `δ_{t(j)}` has a nonzero
    `j`-component, which equals `1` because `δᵢ` is idempotent and `Bⱼ` is a field.
  - From `δᵢ x = δᵢ · xᵢ`, the `j`-component of `g` is `x ↦ algebraMap (x_{t(j)})`.
  - `t` is injective. If `t(j) = t(j')` with `j ≠ j'`, the preimage `x` of the idempotent
    `Pi.single j 1` would have `x_{t(j)} = 1` and `x_{t(j)} = 0`.
  - `t` is surjective. If `i` is not a value of `t`, then `g(δᵢ) = 0`, so `δᵢ = 0`, which is false.
  - Let `c` be the inverse of `t`.
- `exists_placesAbove_equiv_of_tensor_algEquiv_pi` applies this to `e⁻¹` followed by the bijection
  `finiteTensorMap p` (`AlgEquiv.ofBijective`). `splitPlaceCoordinates` proves the statement with
  it.
- `splitPlaceTensorEquiv`: on a pure tensor `⨂_w v_w`, both representations act factorwise. The
  reindexing sends the `c i`-factor `π_{c i}(h_{c i}(g)) v_{c i}` to position `i`. There it equals
  `π_{c i}(GL_n(K_p → L_{c i})(GL_n(eᵢ)(g))) v_{c i}`, because the matrix entries agree by `hc`.
  Linear maps that agree on pure tensors are equal (`PiTensorProduct.ext`).

## Provenance

This is internal infrastructure for the split places of the globalizations in Henniart–Lemaire,
*Changement de base et induction automorphe pour `GL_n` en caractéristique non nulle*, Mém. SMF 124
(2011), II.6.16 (printed pp. 131–132), and Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula*, Annals of Math. Studies 120 (1989), Chapter 1, §6.3 (printed
pp. 54–57). At a place `v` split in `E`, the local algebra `E_v = E ⊗ F_v` is identified with a
product of copies of `F_v`, and representations of `G(E_v)` with tensor products of
representations of the factors. This is Henniart–Lemaire II.2.8 (printed pp. 67–69) and II.2.15
(printed pp. 76–77), and Arthur–Clozel, Chapter 1, §5 (printed pp. 48–49). The module makes this
identification explicit for the canonical decomposition `K_p ⊗_K L ≅ ∏_{w | p} L_w`.
