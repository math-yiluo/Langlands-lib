# Relative descent preserves discrete infinitesimal characters

The module `Langlands.BaseChange.TwistedLeviDiscreteSupportPreservationStatement`
states that the descent operator `i_C ∘ r_C` on twisted characters of a Levi
product of `GL_n(E)` preserves the span of the irreducible twisted characters
with discrete infinitesimal character. It does not prove it. The declaration is
in the namespace `Langlands.BaseChange.TwistedLeviPaleyWiener`.

## Statement

`TwistedLeviDiscreteSupportPreservationStatement.{u, v, z} : Prop` has the
field and topology preamble of `TwistedLeviDiscretePaleyWienerStatement` in
`Langlands.BaseChange.TwistedLeviPaleyWienerStatements`. Here `F : Type u` is a
nonarchimedean local field of characteristic zero, `E : Type v` is a field with
an `F`-algebra structure and the module topology, and `σ : E ≃ₐ[F] E` and
`l n : ℕ` satisfy `IsCyclicAlgebra σ l`. Every Levi product
`C.Levi E = ∏ᵢ GL_{Cᵢ}(E)` carries its Borel σ-algebra and the instances
`levi_t2Space_of_finite`, `levi_locallyCompactSpace_of_finite` and
`levi_totallyDisconnectedSpace_of_finite`. Write `M_B = B.Levi E`, with the
entrywise action `leviAut σ B` of `σ`.

The statement quantifies over block shapes `B C : BlockShape n` with
`hCB : C.parabolic E ≤ B.parabolic E`, so `C` refines `B` and may equal it, and
over arbitrary Haar measures `μ` on `M_B` and `ν` on `M_C`. It also quantifies
over complex linear maps

```
CT : SchwartzBruhat (M_B) →ₗ[ℂ] SchwartzBruhat (M_C)
L  : SchwartzBruhat (M_C) →ₗ[ℂ] SchwartzBruhat (M_B)
```

with two hypotheses:

- `IsLeviInductionTransfer σ B μ C ν CT` (in
  `Langlands.BaseChange.TwistedLeviPaleyWiener`). For every admissible
  representation `Ξ` of `M_C` on a space in `Type z`, every
  `BΞ : Ξ ≅ Ξ ∘ leviAut σ C` and every admissibility witness of the
  unnormalized induction `Ind_{relParabolic E B C}^{M_B} (Ξ ∘ relProjection E B C)`,
  the twisted character of `(Ξ, BΞ)` composed with `CT` is the twisted
  character of that induction with `relInducedSigmaIntertwiner σ B C Ξ BΞ`.
- `IsLeviJacquetTransfer σ hCB μ ν L` (in
  `Langlands.BaseChange.TwistedLeviJacquetTraceRealizationStatement`). For
  every test function `f` on `M_C`, every admissible finite-length
  representation `ρ` of `M_B` on a space in `Type z` and every
  `A : ρ ≅ ρ ∘ leviAut σ B`, the relative Jacquet module `relJacquet hCB ρ` is
  admissible of finite length. Moreover, the twisted trace of `(ρ, A)` at
  `L f` equals the twisted trace at `f` of that Jacquet module with
  `relJacquetSigmaIntertwiner σ hCB A`.

The conclusion is that for every `x ∈ leviDiscreteSupportSpan σ B μ`, the
distribution `x ∘ₗ (L ∘ₗ CT)` again lies in `leviDiscreteSupportSpan σ B μ`.

`leviDiscreteSupportSpan σ B μ` (in
`Langlands.BaseChange.TwistedLeviDiscreteSupportFinitenessStatement`) is the
complex span of the twisted characters `twistedDistribution μ π hπ A` of the
irreducible admissible representations `π` of `M_B` on spaces in `Type z`, with
any `A : π ≅ π ∘ leviAut σ B`, for which `HasLeviSigmaDiscreteSupport σ B μ π`
holds. That predicate says that `π` is `σ`-discrete (`IsLeviSigmaDiscrete`), or
that `π` and some `σ`-discrete `ρ` are both subquotients of the unnormalized
induction from the same irreducible cuspidal representation of the Levi
product of a refinement of `B`. The Markdown page of that module explains why
this expresses equality of infinitesimal characters with a `σ`-discrete
representation.

## Meaning of the composite

For a generator `x = twistedDistribution μ π hπ A` and a test function `f` on
`M_B`, the two hypotheses compute `x (L (CT f))` in two steps. First,
`IsLeviJacquetTransfer` applies to `π`, which has finite length since it is
irreducible and admissible. It gives
`x (L (CT f)) = Θ^ν(r_C π, A_N)(CT f)` with `r_C π = relJacquet hCB π` and
`A_N = relJacquetSigmaIntertwiner σ hCB A`. Second, `r_C π` is admissible and
its carrier is a quotient of that of `π`, so it lies in `Type z`. Parabolic
induction preserves admissibility. So `IsLeviInductionTransfer` applies to
`(r_C π, A_N)` and gives
`Θ^ν(r_C π, A_N)(CT f) = Θ^μ(i_C r_C π, relInducedSigmaIntertwiner σ B C (r_C π) A_N)(f)`.
Thus `x ↦ x ∘ₗ (L ∘ₗ CT)` is the operator `i_C ∘ r_C` of Rogawski §8 on twisted
characters, in the unnormalized conventions of `relJacquet` and
`Induction.smoothInduced`. The map `x ↦ x ∘ₗ (L ∘ₗ CT)` is linear, so
preserving the span amounts to sending each generator into the span.

The half modulus character in the unnormalized Jacquet functor cancels the one
in unnormalized induction. So `i_C ∘ r_C` agrees, up to natural equivalence,
with the composite of Rogawski's normalized functors `i_{GM} ∘ r_{MG}`.

## Comparison with the sources

Rogawski (1988), introduction (printed p. 215), treats a connected reductive
group over a `p`-adic field of characteristic `0` with an outer automorphism
`ε` of finite order fixing a minimal parabolic. For `n > 0` and `l > 1` the group
`M_B` is the group of `F`-points of the restriction of scalars from `E` to `F`
of `∏ᵢ GL_{Bᵢ}`, with `ε` the entrywise action of `σ`. The `ε`-stable standard
Levi subgroups include the block diagonal subgroups `M_C` of the refinements
`C`, with standard parabolic `relParabolic E B C`.

In the proof of Proposition 11.2 (printed p. 229), Rogawski writes `R(Θ_disc)`
for the subspace generated by the irreducible `G*`-modules whose infinitesimal
character lies in the component `Θ` and equals that of some `ε`-discrete
representation. He uses that the operators `i_{GM} ∘ r_{MG}` preserve
`R(Θ_disc)`, so the discrete part `F_d` of Proposition 9.1 vanishes for a form
vanishing on `R(Θ_disc)`. Bernstein–Deligne–Kazhdan (1986), §4.3 (printed
p. 185), make the same step for ordinary characters: the operators
`i_{GM} ∘ r_{MG}` preserve `R_disc` because they preserve `R(θ)` for each
`θ ∈ Θ(G)`. Here `Θ(G)` is the set of infinitesimal characters, the
`G`-conjugacy classes of cuspidal pairs, and `R(θ)` is the subgroup of the
Grothendieck group generated by the irreducibles with infinitesimal character
`θ` (§2.1, printed p. 181). `R_disc = R(Θ_disc(G))` is the sum of the `R(θ)`
over the discrete infinitesimal characters `θ` (§3.1, printed p. 183). Each
`R(θ)` is preserved because induction and the Jacquet functor are compatible
with infinitesimal characters (§2.4, printed pp. 182–183): `r_{MG}` maps
`R(S)` into `R(i_{GM}^{-1}(S))` and `i_{GM}` maps `R(S_M)` into
`R(i_{GM}(S_M))`, applied to `S = {θ}`. The present statement is this
preservation for the span `leviDiscreteSupportSpan`. It is a statement about
the given transfer maps `CT` and `L`, for every pair of maps satisfying the two
hypotheses.

The following argument explains why it holds; it is not a Lean result of this
module. It uses Rogawski's normalized functors (§3, printed p. 218), with
`G = M_B` and `M = M_C`. By the cancellation of half modulus characters noted
above, the composite with `L ∘ₗ CT` acts on twisted characters as
`i_{GM} ∘ r_{MG}`, with the intertwiner induced from the given one. The
natural equivalence between the two composites commutes with the induced
intertwiners, because `σ` preserves the relative modulus character.

*Rescaling the intertwiner.* Let `x = twistedDistribution μ π hπ A` be a
generator. Since `σ` has order `l`, the `l`-th power of `A` is a
self-intertwiner of the irreducible admissible representation `π`. By Schur's
lemma for irreducible admissible representations, it is a nonzero scalar
`c`. Choose an `l`-th root `c'` of `c` and put `A' = c'⁻¹ A`, so that
`A'^l = 1`. The twisted trace is linear in the intertwiner, so `x = c' x'`
with `x' = twistedDistribution μ π hπ A'`. Composition with `L ∘ₗ CT` is
linear, so it suffices to show that `x' ∘ₗ (L ∘ₗ CT)` lies in the span. Now
`A'` extends `π` to a module over the semidirect product
`M_B* = M_B ⋊ ⟨σ⟩`, in which `σ` has order `l`. That is Rogawski's setting
`M*`, with `ε` acting by `A'`. By §3 (printed p. 218), `i_{GM} r_{MG} π` is
again an `M_B*`-module, with `ε` acting by the intertwiner induced from
`A'`. The meaning of the composite shows that `x' ∘ₗ (L ∘ₗ CT)` is the
twisted character of this module.

*Infinitesimal character.* Let `θ` be the infinitesimal character of `π`, the
class of a cuspidal pair `(M', ρ')` of `M_B` for normalized induction, with
`π` a constituent of `i_{GM'}(ρ')`. Since `π` satisfies
`HasLeviSigmaDiscreteSupport`, `θ` is the infinitesimal character of a
`σ`-discrete representation. This uses the comparison of that predicate with
infinitesimal characters cited above, which passes between unnormalized
and normalized induction by a half modulus twist of the cuspidal datum. The
geometric lemma, recalled in the proof of Rogawski, Lemma 8.1 (printed
p. 222) from Bernstein–Zelevinsky, filters `r_{MG} ∘ i_{GM'}(ρ')`. Its
successive quotients are `i_{M, M(w)'} ∘ w ∘ r_{M'(w), M'}(ρ')` for `w` in
`W(M, M')`, where `M(w)' = M ∩ wM'w⁻¹` and `M'(w) = M' ∩ w⁻¹Mw`, and all
functors are normalized. Cuspidality of `ρ'` kills every quotient with
`M'(w) ≠ M'`. The surviving quotients are the normalized inductions to `M`
of the cuspidal pairs `(wM'w⁻¹, wρ')` with `wM'w⁻¹ ⊂ M`. By transitivity of
normalized induction, inducing them to `M_B` gives `i_{G, wM'w⁻¹}(wρ')`.
Every irreducible constituent of that induction has infinitesimal character
the class of `(wM'w⁻¹, wρ')`, which is `θ`. In the notation of
Bernstein–Deligne–Kazhdan, `i_{GM} ∘ r_{MG}` maps `R(θ)` into `R(θ)`. Both
functors are exact and preserve finite length. So `i_{GM} r_{MG} π` has
finite length, and each of its irreducible constituents has infinitesimal
character `θ` and therefore satisfies `HasLeviSigmaDiscreteSupport`.

*Twisted dévissage.* A composition series of the finite-length
`M_B*`-module `i_{GM} r_{MG} π` has irreducible `M_B*`-modules as
subquotients, and the twisted trace is additive along it. Rogawski, Lemma 2.1
(printed p. 217), describes each irreducible `M_B*`-module `W`. Either its
restriction to `M_B` is a direct sum of `t > 1` inequivalent constituents
cyclically permuted by `ε`, so `W` lies in `Irr(M_B*)⁰`, and its twisted
character vanishes (§5, printed p. 218; compare Corollary 2.3, printed
p. 217). Or `t = 1`, so the restriction of `W` to `M_B` is irreducible, and
the action of `ε` is an intertwiner from it to its twist by `σ`. Hence
`x' ∘ₗ (L ∘ₗ CT)` is a sum of twisted characters of irreducible admissible
constituents of `i_{GM} r_{MG} π`, each with an intertwiner. By the previous
step, each of these constituents satisfies `HasLeviSigmaDiscreteSupport`.
The induced model has carrier in `Type (max v z)`. An irreducible admissible
representation of `M_B` has countable dimension, so each constituent is
equivalent to one on a space in `Type z`, with the same twisted characters
(`Langlands.BaseChange.twistedDistribution_eq_of_equivalent` in
`Langlands.BaseChange.SigmaLiftTransport`). So `x' ∘ₗ (L ∘ₗ CT)` lies in
`leviDiscreteSupportSpan σ B μ`.

**Trivial extension.** For `σ = 1` the automorphism is inner and Rogawski
does not apply. Bernstein–Deligne–Kazhdan, §4.3, give the preservation for
ordinary characters. An intertwiner `A` of an irreducible `π` with `π` is then
a scalar, so its twisted character is a scalar multiple of the character.

**Universes.** The universes `u` of `F`, `v` of `E` and `z` of the
representation carriers are independent. All three definitions in the
hypotheses and the conclusion are taken at the same universes `u, v, z`.

## Sources

- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans.
  Amer. Math. Soc. 309 (1988), 215–229. Literature ID
  `rogawski-1988-twisted-trace-paley-wiener`, SHA-256
  `86fbe930fc1db80a3a0f279db5d83af85b7e37dc7e041d813ebc9f5fdcb7c274`.
  Introduction (p. 215); Lemma 2.1 and Corollary 2.3 (p. 217); §3, the
  normalized functors `i_{ML}` and `r_{LM}` (p. 218); §5, vanishing of
  twisted characters on `Irr(M*)⁰` (p. 218); §8, Lemmas 8.1 and 8.2
  (pp. 222–223); Proposition 9.1 (p. 223); Proposition 11.2 (p. 228) and its
  proof (pp. 228–229). PDF page = printed page − 214.
- J. Bernstein, P. Deligne and D. Kazhdan, *Trace Paley–Wiener theorem for
  reductive p-adic groups*, J. Analyse Math. 47 (1986), 180–192. Literature ID
  `bernstein-deligne-kazhdan-1986-trace-paley-wiener`, SHA-256
  `2f422d01982c19c65541cb15297694b573ec517220fe7ecd3c0ec180c8c1e472`.
  §2.1, infinitesimal characters and `R(θ)` (printed p. 181); §2.4,
  compatibility of `i_{GM}` and `r_{MG}` with infinitesimal characters
  (printed pp. 182–183); §3.1, discrete infinitesimal characters (printed
  p. 183); §4.3 (printed p. 185). PDF page = printed page − 179.
