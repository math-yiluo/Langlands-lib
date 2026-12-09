# The Galois-averaged trace identity from the trace identity on Hecke fibres

Module `Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonReduction`,
namespace `Langlands.BaseChange`. It states and proves

`CyclicInductionDiscreteSeriesSpectralComparisonReductionStatement.{u, v, uV, uW} : Prop :=`
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW} →`
`CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW}`,

that is, the trace identity on the Hecke fibre of `T` implies the Galois-averaged trace identity
at a globalizing place. The proof is the theorem
`cyclicInductionDiscreteSeriesSpectralComparisonReduction`. It applies the main theorem of the
module,

`cyclicInductionDiscreteSeriesSpectralComparison_of_fibreTraceIdentity :`
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement.{u, v, uW} →`
`Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement.{0, 0, 0} →`
`CyclicInductionDiscreteSeriesSpectralComparisonStatement.{u, v, uV, uW}`,

to the Library proof `Langlands.Automorphic.Unramified.inducedEulerCuspidalFiber` of the second
hypothesis.

The module does not prove the fibre trace identity. That identity is the comparison of trace
formulas of Henniart–Herb §§8.2–8.10. `InducedEulerCuspidalFiberStatement` says that cuspidal
representations over `L` with the same induced Euler polynomials are Galois conjugate. This is
Henniart–Herb, Lemma 8.11, proved there in §8.13.

Like the modules it uses, the module declares five local instances: the additive group
structures (`Submodule.addCommGroup`) of the submodule types `RationalInvariantFunctions`,
`ContinuousRationalFunctions`, `FiniteSmoothRationalFunctions`, `AutomorphicForms` and
`LocalRealization.Space`. It also declares two local `LiesOver` instances for the unique place
`w₀` above `v₀`.

## Source

G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, §§8.10–8.11 (printed pp. 177–178).

In their notation the global extension is `E/F` (here `L/K`), `H = GL(m)` and `G = GL(md)`.
§8.10 separates the comparison of trace formulas by the spherical Hecke algebras at the places
`v ∉ S`. Write `b_v` for the spherical transfer from the Hecke algebra of `G_v` to that of `H_v`.
For each cuspidal `π` of `G` with `π ⊗ κ ≅ π`, §8.10 gives
`d ∏_{v∈S} tr(π_v(φ_v) A_v) = Σ_ρ ∏_{v∈S} tr ρ_v(f_v)`. Here `ρ` runs over the cuspidal `ρ` of
`H` such that `tr ρ_v(b_v φ) = tr π_v(φ)` for every `v ∉ S` and every spherical Hecke function
`φ` of `G_v`. By §8.7, `π` can be chosen so that this common functional is
`φ ↦ tr τ_v(b_v φ)`, where `τ` is the cusp selected there. Lemma 8.11 identifies the cuspidal
`ρ` with `tr ρ_v(b_v φ) = tr τ_v(b_v φ)` for all `v ∉ S` and all spherical `φ` with the
conjugates of `τ` under `Gal(E/F)`. Henniart and Herb then use the Galois invariance of traces
at matching functions, with the nonvanishing of §8.7 at the other places of `S`. This gives a
constant `c` with `tr τ_{v₀}(f_{v₀}) = c · tr(π_{v₀}(φ_{v₀}) A_{π,v₀})` for matching `φ_{v₀}`,
`f_{v₀}`.

In the Library this condition on the functionals `φ ↦ tr ρ_v(b_v φ)` takes the form of equality
of induced Euler polynomials at almost every place of `K`, as in
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` and
`Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement`. This is not equality of
the unramified components of `ρ` and `τ`: at a place of `K` that splits in `L`, the induced Euler
polynomial is the product of the Euler polynomials at the places above it, and that product does
not change when the factors are permuted.

The module carries out the part of this argument that follows the separated identity, in the
adapted form of `CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` and
`CyclicInductionDiscreteSeriesSpectralComparisonStatement`:

- It keeps the sum over `j < d` of the traces of `τ ∘ GL(σ₀^j)` that the target statement
  asks for, and does not replace it by `d` times the trace of `τ`.
- At most one cuspidal representation occurs on the `K` side. This follows from the uniqueness
  of weak automorphic induction rather than from strong multiplicity one for `π ⊗ κ ≅ π`.
- When no cuspidal representation occurs on the `K` side, the module proves the second
  alternative of the target statement (the Galois-averaged traces vanish), not `c ≠ 0`.

## Declarations

### Sums over a group along an orbit

Let a finite group `G` act on `X`, and let `y : I → X` be injective with image the orbit of
`x`.

- `sum_comp_orbitIndex`: if `c g` is the index of `g • x`, then
  `∑_{g ∈ G} F (c g) = |Stab_G(x)| · ∑_{i ∈ I} F i`. This is a fibrewise count: the fibre of
  `c` over `i` is a left coset of the stabilizer.
- `sum_pow_inv_orbitIndex`: let `σ ∈ G` have order `d = |G|`, and let `H j = F i` whenever
  `y i = σ^{-j} • x`. Then `∑_{j<d} H j = |Stab_G(x)| · ∑_i F i`, since `j ↦ σ^{-j}` is a
  bijection from `Fin d` to `G`.
- `mul_sum_pow_inv_orbitIndex`: if moreover `HasSum (fun i => a i * F i) s` and every `a i`
  equals `a₀`, then `a₀ · ∑_{j<d} H j = |Stab_G(x)| · s`.

### Transport of a `κ`-intertwiner

- `IsKappaIntertwiner.transport`: if `A` is a `κ`-intertwiner of `π` and `e : π ≃ π'` is an
  equivalence of representations of `GL_N(F)`, then `e ∘ A ∘ e⁻¹` is a `κ`-intertwiner of
  `π'`.

### The Galois action at the unique place above `v₀`

- `tensorCongr_refl_apply`: on `K_v ⊗_K L`, the map `id ⊗ σ` is the same whether the identity
  of `K_v` is taken `K_v`-linear or `K`-linear.
- `tensorUniqueCompletion_symm_pow_apply`: let `w₀` be the unique place of `L` above `v₀`. Let
  `ψ : K_{v₀} ⊗_K L ≃ E` carry `id ⊗ σK` to `σ₀`. Then
  `θ = tensorUniqueCompletion ∘ ψ⁻¹ : E ≃ L_{w₀}` carries `σ₀^k` to the extension
  `uniquePlaceCompletionAutEquiv w₀ hw₀ (σK^k)` of `σK^k` to `L_{w₀}`. The case `k = 1` is
  `tensorUniqueCompletion_congr`, and the general case follows by induction on `k`.

### Local components of Galois conjugates at the unique place

- `nonempty_equiv_presentationComponentVia_of_galoisConjugate`: let `U` be the Galois conjugate
  of `T` by `g`, with irreducible components at `w₀`. Let the ring endomorphism `s` of `E` be
  carried by `θ` to the inverse of the extension of `g` to `L_{w₀}`. Then the component of `U`
  at `w₀` read through `θ` is equivalent to that of `T` composed with `GL(s)`. The proof uses
  `CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_galoisConjugate`.
- `nonempty_equiv_comp_pow_of_galoisConjugate`: let the component of `T` at `w₀`, read through
  `θ`, be equivalent to `τ`, and let `U` be the conjugate of `T` by `σK^{-k}`. Then
  `τ ∘ GL(σ₀^k)` is equivalent to the component of `U` at `w₀` read through `θ`.

### At most one weak automorphic induction

- `isoClass_eq_of_isArithmeticWeakInductionOf`: two cuspidal representations of `GL_{n+1}` over
  `K` whose spectral systems are both arithmetic weak automorphic inductions of the spectral
  system of the same cuspidal `T` over `L` are isomorphic. The proof applies
  `Langlands.Automorphic.Unramified.weakInductionUniqueness_of_cuspidalEulerConstituentRecovery`
  to the third component of `cuspidalSpectralRigidity`,
  `CuspidalEulerConstituentRecoveryStatement` (strong multiplicity one in the form of the
  recovery of cuspidal constituents from Euler polynomials).

### The component at `v₀` of a cuspidal representation with unitary central character

Let `Π` be the component at `v` of a spectral presentation `D` of a cuspidal representation of
`GL_{n+1}` over `K`. It is read on `GL_N(F)` through `φ : K_v ≃ F` and `n + 1 = N`, as
`presentationComponentReindexed D v φ hn`.

- `surjective_map_symm_comp_reindex_symm`: the map `GL_N(F) → GL_{n+1}(K_v)` through which `Π`
  is read is surjective.
- `isIrreducible_presentationComponentReindexed` and
  `isUnitarizable_presentationComponentReindexed`: irreducibility and unitarizability pass
  from the component to `Π`.
- `presentationComponentReindexed_comp_reindex_apply`: composed back with the relabelling
  `n + 1 = N`, `Π` is the component read through `generalLinearRingEquiv φ⁻¹`.
- `isGeneric_presentationComponentReindexed_universeLift`: let the representation have unitary
  central character and irreducible admissible components. Then, after the relabelling
  `n + 1 = N`, the universe lift of `Π` (`universeLiftRepresentation`) is generic for some
  unitary additive character of `F`. The proof uses
  `CuspidalSpectralPresentation.exists_generic_at_completion`, transports along `φ` with
  `Langlands.TraceFormula.isGeneric_of_ringEquiv`, and transports along `universeLiftEquiv`.

## The proof of the main theorem

Fix the data of `CyclicInductionDiscreteSeriesSpectralComparisonStatement`, with `m = r + 1`.
`compactSpace_adeleQuotient` gives compactness of the adele quotients of `K` and `L`, and `L/K`
is Galois. `subsingleton_finitePlacesAbove_of_tensorField` gives a unique place `w₀` of `L`
above `v₀`. Put `n = (r + 1)d − 1`. The fibre trace identity applied to these data gives Haar
measures `μG`, `μH` and the following objects:

- a cuspidal `T` over `L`, with presentation `P`, whose component at `w₀` read through
  `θ = tensorUniqueCompletion ∘ ψ⁻¹` is equivalent to `τ`;
- the family `ρ i`, `i ∈ I`, with coefficients `a i`;
- the family `Ξ j`, `j ∈ J`, with intertwiners `A j` and coefficients `c j`;
- for every matching pair `(φ', f)` with the support conditions, a number `s` with
  `∑_i a i · tr ρ_{i,w₀}(f) = s = ∑_j c j · tr(Ξ_{j,v₀}(φ') ∘ A j)`, both sums converging.

The proof then runs as follows.

1. *The fibre over `L`.* Each `ρ i` has the induced Euler polynomials of `T` at almost every
   place of `K`. `InducedEulerCuspidalFiberStatement` therefore makes the class of `ρ i` a
   Galois conjugate `g • [T]` (action `CuspidalOperatorRealization.IsoClass.galoisAction`).
   The fibre trace identity puts every conjugate among the `ρ i`, and `i ↦ [ρ i]` is
   injective. So `I` is finite (it injects into `Gal(L/K)`) and every `a i` equals `a₀`.
2. *The Galois group.* `Gal(L/K)` has order `d` (`IsGalois.card_aut_eq_finrank`) and `σK` has
   order `d`.
3. *The components at `w₀`.* Let `j < d`, and let `i` be the index with
   `[ρ i] = σK^{-j} • [T]`. By `nonempty_equiv_comp_pow_of_galoisConjugate`, `τ ∘ GL(σ₀^j)` is
   equivalent to the component of `ρ i` at `w₀` read through `θ`. So `τ ∘ GL(σ₀^j)` is
   admissible (`isAdmissible_of_equiv`), which gives the admissibility witnesses `hτσ` of the
   target. Its character distribution is that of `ρ_{i,w₀}`
   (`Character.distribution_eq_of_equiv`).
4. *Counting.* By `mul_sum_pow_inv_orbitIndex`, for every matching `(φ', f)`,
   `a₀ · Σ(f) = |Stab([T])| · s`, where `Σ(f) = ∑_{j<d} tr(τ ∘ GL(σ₀^j))(f)` and `Stab([T])`
   is the stabilizer of `[T]` in `Gal(L/K)`.
5. *No representation over `K`.* If `J` is empty, then `s = 0`, so `Σ(f) = 0` because
   `a₀ ≠ 0`. This is the second alternative of the target statement.
6. *One representation over `K`.* Otherwise, let `j₀ ∈ J`. All `Ξ j` are arithmetic weak
   inductions of `P`'s spectral system. So `isoClass_eq_of_isArithmeticWeakInductionOf` and
   the injectivity of `j ↦ [Ξ j]` make `J` a singleton, and
   `s = c j₀ · tr(Π(φ') ∘ A j₀)` with `Π = presentationComponentReindexed (D j₀) v₀ φ hn`.
   The first alternative of the target statement holds with the following data:
   - `V = ULift ((D j₀).localComponent v₀).Space`;
   - `π = universeLiftRepresentation Π`, which is admissible (`isAdmissible_universeLift_iff`);
   - `A = universeLiftEquiv ∘ A j₀ ∘ universeLiftEquiv⁻¹`;
   - `c = |Stab([T])| / a₀ · c j₀`.

   `π` is irreducible (`isIrreducible_presentationComponentReindexed`,
   `isIrreducible_universeLift_iff`). It is unitarizable (`cuspidalUnitaryLocalUnitarity` and
   `isUnitarizable_presentationComponentReindexed`) and generic
   (`isGeneric_presentationComponentReindexed_universeLift`). `A` is a `κ`-intertwiner by
   `IsKappaIntertwiner.transport`. The twisted trace does not change under the lift
   (`twistedDistribution_eq_of_equivalent`), so step 4 gives `Σ(f) = c · tr(π(φ') ∘ A)`.

The second hypothesis is used at universes `{0, 0, 0}`, since `K`, `L` and the presentations
in `CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` are at `Type` and `{0, 0}`. The universe lift makes the carrier of `π` live in
the arbitrary universe `uV` of the target statement.

## The statement and its proof

`CyclicInductionDiscreteSeriesSpectralComparisonReductionStatement` is the implication from
`CyclicInductionDiscreteSeriesFibreTraceIdentityStatement` to
`CyclicInductionDiscreteSeriesSpectralComparisonStatement`, at the universes of the target
statement. It is an internal statement that isolates the part of Henniart–Herb §8.11 described
above. `cyclicInductionDiscreteSeriesSpectralComparisonReduction` proves it by applying
`cyclicInductionDiscreteSeriesSpectralComparison_of_fibreTraceIdentity` to a proof of the fibre
trace identity and to `inducedEulerCuspidalFiber.{0, 0, 0}`.
