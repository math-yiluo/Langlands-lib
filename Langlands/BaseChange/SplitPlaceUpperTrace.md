# The twisted trace of the grouped local factor of a stable cusp at a split place

Module `Langlands.BaseChange.SplitPlaceUpperTrace`, namespace `Langlands.BaseChange`. It states
`SplitPlaceUpperTraceStatement.{u, v, uW}` and proves it as `splitPlaceUpperTrace`. The
statement has the proposition `SplitTensorTwistedTraceStatement.{u, v}` (module
`Langlands.BaseChange.SplitTensorTwistedTraceStatement`) as a hypothesis; this module does not
prove that proposition.

## Statement

The data are:

- number fields `K : Type u` and `L : Type v` with `L` an algebra over `K`, the adele quotient
  of `L` compact (`CompactSpace (AdeleQuotient L)`), an automorphism `σ : L ≃ₐ[K] L` and a
  finite place `p` of `K`, with completion `K_p = p.adicCompletion K`, a nonarchimedean local
  field;
- natural numbers `m` and `r`, a cuspidal operator realization `T` of `GL_{r+1}` over `L` whose
  class is `σ`-stable (`T.isoClass.IsGaloisStable σ`) and a spectral presentation
  `P : CuspidalSpectralPresentation.{v, uW} T` whose local components `P.localComponent w` at
  all places `w` of `L` above `p` are irreducible (`LocalRealization.IsIrreducible`);
- the hypothesis `SplitTensorTwistedTraceStatement.{u, v}`.

The ring `K_p ⊗_K L` carries its module topology over `K_p`. The groups `GL_{r+1}(K_p)`,
`GL_{r+1}(K_p ⊗_K L)` and `GL_{r+1}(K_p^{m+1})` carry the topologies of their coefficient rings
(`K_p^{m+1} = Fin (m + 1) → K_p` with the product topology) and their Borel σ-algebras.

The statement is universal in the following further data:

- an enumeration `ι : Fin (m + 1) ≃ FinitePlacesAbove L p` of the places above `p` and an
  isomorphism of `K_p`-algebras `Θ : K_p ⊗_K L ≃ K_p^{m+1}` such that, for every `y` and `i`,
  the `ι i`-component of `finiteTensorMap p y` is the image of the coordinate `Θ y i` under the
  completed inclusion `K_p → L_{ι i}`, and such that `Θ((id ⊗ σ) y)` is the cyclic shift
  `splitCyclicShift K_p (m + 1)` of `Θ y`;
- a coordinate `i₀ : Fin (m + 1)` and a place `w₀` above `p` with `w₀ = ι i₀`;
- an admissibility proof `hA` of `π = splitPlaceComponent p P w₀`, the representation of
  `P.localComponent w₀` read on `GL_{r+1}(K_p)` through the completed inclusion `K_p → L_{w₀}`
  (module `Langlands.BaseChange.SplitPlaceAuxiliaryTests`).

Let `G = splitPlaceGroupedRep p P.localComponent`. This is the representation
`g ↦ ⨂_w Π_w(g_w)` of `GL_{r+1}(K_p ⊗_K L)` on `⨂[ℂ] w, (P.localComponent w).Space`, the
tensor product over the places `w` above `p`, where `Π_w` is the representation of
`P.localComponent w` and `g_w` is the image of `g` under the `w`-component of
`finiteTensorMap p`. In Lean it is `TraceFormula.tensorPullbackRepresentation (r + 1)` of the
ring maps `(Pi.evalRingHom _ w).comp (finiteTensorMap p).toRingHom` and the representations
`(P.localComponent w).representation`. The conclusion is:

1. `G` is admissible;
2. `G` is irreducible;
3. for every admissibility proof `hG` of `G` and every `id ⊗ σ`-intertwiner `A` of `G`
   (`SigmaIntertwiner`: a linear automorphism `A` with `A ∘ G(g) = G(g^{id ⊗ σ}) ∘ A`), there
   is a complex number `a ≠ 0` such that, for

   - every Haar measure `μF` on `GL_{r+1}(K_p)` and every Haar measure `μE` on
     `GL_{r+1}(K_p ⊗_K L)` such that the pushforward of `μE` by the matrix map of `Θ` is a split
     product Haar measure for `μF` (`IsSplitProductHaar`), and
   - every matched array `(f, ψ, ψw, φ)` for these data
     (`IsSplitPlaceMatchedArray p σ ι Θ μF μE f ψ ψw φ`, module
     `Langlands.BaseChange.SplitPlaceAuxiliaryTests`),

   the twisted trace of `φ` equals `a` times the trace of `f`:

   ```lean
   twistedDistribution μE (splitPlaceGroupedRep p P.localComponent) hG A.toLinearMap φ =
     a * Character.distribution μF (splitPlaceComponent p P w₀) hA f
   ```

The number `a` depends on `A` (and on the data before it) and not on the measures or on the
array. Of the clauses of a matched array the proof uses two: the upper test is the split
tensor of the factors read through `Θ`, `φ g = splitTensor ψ (Θ g)`, and the ordered
convolution `convolutionProduct μF ψ` of the factors is `f`.

The statement does not assume that `L/K` is cyclic or that the place is split in any other
sense than through the coordinates `(ι, Θ)`. Such coordinates exist when `L/K` is cyclic-shift
split at `p` (`SplitPlaceCompletionCoordinatesStatement`, module
`Langlands.BaseChange.SplitPlaceCompletionCoordinates`), and
`SplitPlaceAuxiliaryTestsStatement` gives matched arrays for its coordinates and the first
coordinate `i₀ = 0`.

## Other declarations

Tensor powers:

- `splitTensorRep_eq_external_comp`: `splitTensorRep ρ` of `GL_n(F^l)` is the external tensor
  product `FiniteTensor.external` of the constant family `ρ` composed with the product
  coordinates `splitGLCoordinates F n l`;
- `isAdmissible_splitTensorRep`: for a commutative topological ring `F`, the tensor power of an
  admissible representation of `GL_n(F)` is admissible;
- `isIrreducible_splitTensorRep`: the tensor power of an irreducible admissible representation
  is irreducible.

Reindexing, for a commutative ring `A`, commutative rings `B j`, ring maps `h j : A → B j` and
representations `ρ j` of `GL_n(B j)` on `V j`:

- `tensorPullbackRepresentation_tprod`: the formula of
  `TraceFormula.tensorPullbackRepresentation n h ρ` on pure tensors;
- `tensorReindex ι`, `tensorReindex_tprod`: for a bijection `ι : I ≃ J`, the linear equivalence
  `⨂ j, V j ≃ ⨂ i, V (ι i)` sending `⨂ x_j` to `⨂ x_{ι i}`;
- `tensorPullbackSplitEquiv ι a c hc π X`: let `ι : Fin l ≃ J`, let `a i : F → B (ι i)` be ring
  maps and `c : GL_n(A) → GL_n(F^l)` a group homomorphism such that the `i`-th coordinate of
  `c g`, mapped entrywise by `a i`, is the image of `g` under `h (ι i)`. Equivalences `X i`
  from `ρ (ι i)` read on `GL_n(F)` through `a i` to one representation `π` give an equivalence
  from `tensorPullbackRepresentation n h ρ` to `splitTensorRep π` composed with `c`.

At a finite place `p`, with `K_p ⊗_K L` carrying a topology that is the module topology over
`K_p`:

- `splitTensorCoordinatesIntertwiner ρ Θ hΘ`: if `Θ : K_p ⊗_K L ≃ K_p^l` carries `id ⊗ σ` to
  the cyclic shift, `splitTensorShift` is an `id ⊗ σ`-intertwiner of `splitTensorRep ρ`
  composed with the isomorphism of topological groups `splitCoordinatesGLEquiv p Θ (r + 1)`;
- `splitUpperTrace_of_equiv`: assume in addition that `K_p` is a nonarchimedean local field
  (instances `ValuativeRel` and `IsNonarchimedeanLocalField`), that `K_p ⊗_K L` is a
  topological ring and that the three groups `GL_{r+1}(K_p)`, `GL_{r+1}(K_p ⊗_K L)`,
  `GL_{r+1}(K_p^{m+1})` are Hausdorff, locally compact and totally disconnected. Let `Θ` carry
  `id ⊗ σ` to the cyclic shift, let `π` be an irreducible admissible representation of
  `GL_{r+1}(K_p)` on a space `W : Type uW`, assume `SplitTensorTwistedTraceStatement.{u, uW}`,
  and let `R` be a representation of `GL_{r+1}(K_p ⊗_K L)` with an equivalence to
  `splitTensorRep π` composed with `splitCoordinatesGLEquiv p Θ (r + 1)`. With the Borel
  σ-algebras on the three groups, `R` is admissible and irreducible, and for every admissibility
  proof of `R` and every `id ⊗ σ`-intertwiner `A` of `R` there is `a ≠ 0` such that
  `twistedDistribution μE R hG A φ = a * Character.distribution μF π hA (convolutionProduct μF ψ)`
  for all Haar measures `μF`, `μE` with the pushforward of `μE` by `Θ` a split product Haar
  measure for `μF`, all families `ψ` of `m + 1` Schwartz–Bruhat functions on `GL_{r+1}(K_p)`
  and every Schwartz–Bruhat function `φ` on `GL_{r+1}(K_p ⊗_K L)` with
  `φ g = splitTensor ψ (Θ g)` for all `g`.

For a family `Λ` of local realizations `Λ v : LocalRealization L (r + 1) v` at the finite
places `v` of `L`:

- `splitPlaceGroupedRep p Λ`: the representation `g ↦ ⨂_w Λ_w(g_w)` of `GL_{r+1}(K_p ⊗_K L)`
  described above, with `Λ w` in place of `P.localComponent w`;
- `splitPlaceFamilyComponent p Λ w`: the representation of `Λ w` read on `GL_{r+1}(K_p)`
  through the completed inclusion `K_p → L_w`. For `Λ = P.localComponent` it is
  `splitPlaceComponent p P w` by definition;
- `splitPlaceGroupedRepEquiv p Λ ι Θ hι i₀ X`: in completion coordinates `(ι, Θ)`, equivalences
  `X i` from the component at `ι i` to the component at `ι i₀` give an equivalence from
  `splitPlaceGroupedRep p Λ` to the tensor power of the component at `ι i₀` composed with
  `splitCoordinatesGLEquiv p Θ (r + 1)`;
- `splitUpperTrace_of_family`: under the instance hypotheses of `splitUpperTrace_of_equiv`, in
  completion coordinates `(ι, Θ)` in which `id ⊗ σ` is the cyclic shift, if every component at
  `ι i` is equivalent to the component `π` at `ι i₀`, if `π` is irreducible and admissible and
  `SplitTensorTwistedTraceStatement.{u, v}` holds, then the conclusion of
  `splitUpperTrace_of_equiv` holds for `R = splitPlaceGroupedRep p Λ` and `π`.

## Sources

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1. In §5, printed pp. 48–49, the group at a split place is
`G(E) = G(F) × ⋯ × G(F)` with `σ` the cyclic shift, and a tensor test matches the convolution
of its factors ((5.1)–(5.2)). In §6.3, printed p. 56, the Shintani identities at the split
places are used without proof ("obviously true at the split places"), and on printed p. 57,
in the paragraph before (6.5), a `σ`-stable cusp `Π` has `Π_{v₂} = (π_{v₂})^{⊗ℓ}` at the split
auxiliary place `v₂`.

The statement here is a derived form of these two facts for the tensor product of the supplied
local components of a presentation: it identifies that tensor product with a tensor power in
the actual completion coordinates, and it gives the trace identity for an arbitrary
intertwiner, hence up to the nonzero scalar `a`, where the source normalizes the intertwiner.
The trace identity for the tensor shift itself is the hypothesis
`SplitTensorTwistedTraceStatement`. The statement does not compare the local factor at `p` of
the global summand with this tensor product.

## Proof

**Tensor powers.** `splitTensorRep ρ` and the external tensor product composed with
`splitGLCoordinates` have the same value at each group element. Admissibility of the external
tensor product of admissible representations is `FiniteTensor.isAdmissible_external`, and
pullback along an isomorphism of topological groups preserves it
(`isAdmissible_comp_continuousMulEquiv`). Irreducibility is `FiniteTensor.isIrreducible_external`
with Schur's lemma for irreducible admissible representations
(`admissibleSchur_scalarEndomorphism`), and `isIrreducible_comp_continuousMulEquiv_iff`.

**Reindexing.** The linear equivalence of `tensorPullbackSplitEquiv` is `tensorReindex ι`
followed by `PiTensorProduct.congr` of the `X i`. On a pure tensor `⨂ x_j` both composites
with the group action give the pure tensor with `i`-th factor `X_i(ρ_{ι i}(h_{ι i} g) x_{ι i})`:
on one side directly, on the other by the intertwining property of `X i` at the `i`-th
coordinate of `c g` and the hypothesis on `c`. `PiTensorProduct.ext` concludes.

**The shift.** `splitTensorShift_comp` says that the shift intertwines `splitTensorRep ρ` with
its twist by `splitCyclicShift`. By `map_entrywiseAut_tensorCongr` (module
`Langlands.BaseChange.SplitPlaceStableTensor`) the matrix map of `Θ` carries the entrywise
action of `id ⊗ σ` to that of the shift, which gives `splitTensorCoordinatesIntertwiner`.

**`splitUpperTrace_of_equiv`.** Write `e = splitCoordinatesGLEquiv p Θ (r + 1)` and
`R₀ = splitTensorRep π ∘ e`. By the first paragraph `R₀` is admissible and irreducible; both
properties pass to `R` along the equivalence `E : R ≃ R₀` (`isAdmissible_of_equiv`,
`Clifford.isIrreducible_of_equiv`). Let `S` be the shift intertwiner of `R₀`. Transported to
`R` by `E⁻¹` (`SigmaIntertwiner.transport`) it is an `id ⊗ σ`-intertwiner of `R`, so by Schur's
lemma (`SigmaIntertwiner.exists_smul_toLinearMap`) `A = a • E⁻¹ S E` with `a ≠ 0`. Then

- `twistedDistribution μE R hG A φ = a * twistedDistribution μE R₀ _ S φ`, by linearity in the
  intertwiner (`twistedDistribution_smul`) and invariance under equivalence
  (`twistedDistribution_eq_of_equivalent`);
- `twistedDistribution μE R₀ _ S φ` is the twisted distribution of `splitTensorRep π` for the
  pushforward of `μE` by `e`, at the test `φ ∘ e⁻¹` (`twistedDistribution_comp_equiv`). The
  pushforward by `e` is the pushforward by the matrix map of `Θ`, a Haar measure and by
  hypothesis a split product Haar measure for `μF`, and `φ ∘ e⁻¹` is the split tensor of `ψ`;
- `SplitTensorTwistedTraceStatement` evaluates this as
  `Character.distribution μF π hA (convolutionProduct μF ψ)`.

**Families and the main statement.** `splitPlaceGroupedRepEquiv` is `tensorPullbackSplitEquiv`
for the completed inclusions `a i : K_p → L_{ι i}` and `c = e`; its hypothesis on `c` is the
coordinate property of `Θ` entrywise. `splitUpperTrace_of_family` is `splitUpperTrace_of_equiv`
with this equivalence. For the main statement, the component `π` at `w₀ = ι i₀` is irreducible
because it is the irreducible representation of `P.localComponent w₀` composed with the
entrywise completed inclusion, an isomorphism of topological groups
(`splitPlaceComponent_eq_comp_fieldEquiv`, `algebraMap_surjective_of_coordinates`). The
components at all `ι i` are equivalent to it by
`nonempty_localComponent_comp_algebraMap_equiv_of_split` (module
`Langlands.BaseChange.SplitPlaceStableComponents`), which uses the `σ`-stability of the class
of `T`. `splitUpperTrace_of_family` for `Λ = P.localComponent` gives the three conclusions for
split tensor tests; for a matched array, `φ` is the split tensor of `ψ` through `Θ` and
`convolutionProduct μF ψ = f`.

The lemmas are stated for an arbitrary representation `R` and an arbitrary family `Λ`, and the
main statement instantiates them at the local components of `P` without further computation.
