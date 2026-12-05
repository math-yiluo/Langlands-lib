# Elliptic test functions for cyclic automorphic induction of a supercuspidal representation

The module `Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTestStatement` states, as
the proposition `CyclicInductionSupercuspidalEllipticTestStatement.{u, v, uW}`, that for a
cyclic extension `E/F` of nonarchimedean local fields of characteristic zero, every irreducible
supercuspidal representation `τ` of `H = GL_m(E)` has a pair of functions `φ` on
`G = GL_{md}(F)` and `f` on `H` with matching `κ`-orbital integrals in the sense of
Henniart–Herb, both supported in the regular elliptic set with strongly regular images in the
projective groups, on which `τ` and all its Galois conjugates have one and the same nonzero
trace. The module also defines the condition `IsProjectivelyStronglyRegular` on an element of
`GL_n`. The file states the proposition and does not prove it.

## Notation (Library)

- `IsCyclicAlgebra σ₀ d` (module `Langlands.BaseChange.Norm`): `E/F` is cyclic of degree `d`
  with generator `σ₀`. `LocalClassField.normSubgroup F E` is the norm group `N_{E/F}(E^×)`.
- `restrictionEmbedding b m : H →* G`, the transfer factor `inductionTransferFactor b κ σ₀ e₀`
  (`Δ^H_G` of Henniart–Herb 3.1–3.3) and `AreKappaMatching b κ σ₀ e₀ μG μH φ f` (module
  `Langlands.BaseChange.CyclicInductionTransfer`, Henniart–Herb 3.6): at every `γ ∈ H` whose
  image in `G` is regular semisimple, `Δ^H_G(γ) Λ^G_κ(φ, γ) = Λ^H(f, γ)`, for every right Haar
  measure on the centralizer that is one measure on the common centralizer in `G`, and for all
  quotient measures compatible with `μG` and `μH`. Here
  `Λ^G_κ(φ, γ) = ∫_{G_γ\G} κ(det g) φ(g⁻¹ γ g) dg` when `κ ∘ det` is trivial on `G_γ`, and `0`
  otherwise, and `Λ^H(f, γ) = ∫_{H_γ\H} f(h⁻¹ γ h) dh`.
- `IsRegularElliptic g` (module `Langlands.JacquetLanglands.RegularElliptic`): the
  characteristic polynomial of `g` is separable and irreducible. On `H` it is taken over `E`,
  on `G` over `F`. `IsRegularSemisimple g` (same module): the characteristic polynomial is
  separable.
- `IsProjectivelyStronglyRegular g` (defined in this module) for `g ∈ GL_n(K)`, `K` a field:
  `g` is regular semisimple, and for every `z ∈ K̄^×` and `x ∈ GL_n(K̄)`, where `K̄` is Mathlib's
  `AlgebraicClosure K` and `g` is mapped entrywise to `GL_n(K̄)`, `x g x⁻¹ = z g` implies
  `z = 1`. The definition allows every `n`, but only positive rank is used: the statement below
  applies the predicate in ranks `m` and `md`, which are positive since `0 < m` and `0 < d`
  (`IsCyclicAlgebra.pos`). In rank `n = 0` the predicate holds for no element: `GL_0(K̄)` is
  the trivial group, so `x g x⁻¹ = z g` holds for every `z ∈ K̄^×`, and `K̄^×` contains an
  element `z ≠ 1` since the algebraically closed field `K̄` is infinite. The rest of this item
  assumes `n > 0`.
  For `n > 0` the predicate is the condition of Henniart–Herb 7.2 (v) and 7.3 (v) (printed
  pp. 162–164) that the image of `g` in `PGL_n` be strongly regular, that is, that its
  centralizer be connected: if `g` is regular semisimple with eigenvalues `λ₁, …, λ_n` in `K̄`,
  then `x g x⁻¹ = z g` holds for some `x` exactly when `z {λ_i} = {λ_i}`, the map `x ↦ z` is a
  homomorphism from the centralizer of the image of `g` in `PGL_n(K̄)` onto this group of `z`,
  which is finite by the third consequence below, and its kernel is the image of the torus
  centralizing `g`, which is connected. Three consequences are used below, all for `n > 0`.
  - It implies the rational condition: if `x ∈ GL_n(K)`, `z ∈ K^×` and `x g x⁻¹ = z g`, then
    `z = 1`.
  - A regular semisimple `g` with nonzero trace satisfies it: taking traces in
    `x g x⁻¹ = z g` gives `tr g = z tr g`.
  - It depends only on the characteristic polynomial `P` of `g`, and for a local field `K`
    the set of `g ∈ GL_n(K)` satisfying it is open. Its first part, regular semisimplicity,
    says that `P` is separable, so it fails exactly on the closed locus where the
    discriminant of `P` vanishes. On the regular semisimple locus the second part is a
    condition on the coefficients: with `e_k` the elementary symmetric functions of the
    eigenvalues, `z {λ_i} = {λ_i}` says `∏_i (X − z λ_i) = P(X)`, that is `z^k e_k = e_k` for
    all `k`. Taking `k = n` gives `z^n = 1`, since `e_n = det g ≠ 0`. So for regular
    semisimple `g` the second part fails exactly when, for some `n`-th root of unity `z ≠ 1`,
    every coefficient `e_k` with `z^k ≠ 1` vanishes. On all of `GL_n(K)` the complement of the
    predicate is therefore the union of the discriminant-zero locus and the finitely many loci,
    one for each `n`-th root of unity `z ≠ 1`, where the coefficients `e_k` with `z^k ≠ 1`
    vanish. Each of these sets is closed, so the predicate defines an open set.
  It is invariant under conjugation and under multiplication by nonzero scalars of `K`.
- `GeneralLinear.IsSupercuspidal τ` (module
  `Langlands.Representation.Classification.Supercuspidal`): admissible (first component `hτ.1`)
  with vanishing Jacquet coinvariants along every proper block parabolic subgroup and its
  conjugates.
- `entrywiseAut σ m` (module `Langlands.BaseChange.Norm`): the automorphism of `GL_m(E)`
  applying `σ` to every entry.
- `Character.distribution μ ρ hρ f` (module `Langlands.Representation.Character.Basic`): the
  trace of the finite-rank operator `ρ(f) = ∫ f(x) ρ(x) dμ(x)`, integrated over the whole group.

## Statement

`CyclicInductionSupercuspidalEllipticTestStatement.{u, v, uW}` quantifies over a field
`F : Type u` with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
[CharZero F]`; a field `E : Type v` with `[ValuativeRel E] [TopologicalSpace E]
[IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]`;
`σ₀ : E ≃ₐ[F] E` and `d m : ℕ` with `IsCyclicAlgebra σ₀ d` and `0 < m`; a continuous character
`κ : Fˣ →* Circle` with kernel `LocalClassField.normSubgroup F E`; an `F`-basis
`b : Module.Basis (Fin d) F E` and `e₀ ≠ 0` in `E` with `σ₀ e₀ = (−1)^{m(d−1)} e₀` (the data of
the transfer factor, Henniart–Herb 3.2–3.3); and a representation
`τ : Representation ℂ (GeneralLinear m E) W` on a complex vector space `W : Type uW` with
`hτ : GeneralLinear.IsSupercuspidal τ` and `τ.IsIrreducible`. The topologies of `GL_{md}(F)`
and `GL_m(E)` (`LocalFieldTopology.generalLinear_*`) and their Borel σ-algebras are introduced
inside the statement, as in `CyclicInductionSupercuspidalCuspFormMatchingStatement`.

The claim: for all Haar measures `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)` there are
`φ : SchwartzBruhat (GeneralLinear (m * d) F)`, `f : SchwartzBruhat (GeneralLinear m E)` and
`a : ℂ` with

1. `φ g ≠ 0` only if `IsRegularElliptic g` and `IsProjectivelyStronglyRegular g`;
2. `f h ≠ 0` only if `IsRegularElliptic h`, `IsProjectivelyStronglyRegular h`,
   `IsRegularElliptic (restrictionEmbedding b m h)` and
   `IsProjectivelyStronglyRegular (restrictionEmbedding b m h)`;
3. `AreKappaMatching b κ σ₀ e₀ μG μH φ f`;
4. `a ≠ 0` and `Character.distribution μH τ hτ.1 f = a`;
5. for every `k < d` and every proof `hk` that `τ ∘ entrywiseAut (σ₀ ^ k) m` is admissible,
   `Character.distribution μH (τ ∘ entrywiseAut (σ₀ ^ k) m) hk f = a`.

Remarks on the formulation.

- Nothing is assumed on `τ` beyond irreducibility and supercuspidality. In particular `τ` may
  be isomorphic to some of its conjugates, and `E/F` may be ramified.
- An element of `H` whose image in `G` is regular elliptic is regular elliptic in `H`: the
  centralizer of the image in the matrix algebra is the field `F[γ]` of degree `md`, it
  contains `E`, so `E[γ] = F[γ]` has degree `m` over `E` (Henniart–Herb 3.10, printed p. 144).
  The first condition of clause 2 is therefore implied by the third; it is stated so that both
  geometric sides of a comparison can use it directly.
- The projective conditions of clauses 1 and 2 are those of Henniart–Herb 7.3 (v) and 7.2 (v):
  they survive the averaging over the centre `F^×` that turns a compactly supported pair into a
  pair with a central character (7.6, printed pp. 166–167), since both conditions are invariant
  under multiplication by `F^×`. They also give the rational condition used to count classes
  modulo `F^×`. A comparison of simple trace formulas without central character does not need
  them.
- Clause 5 is stated for every admissibility proof, so that no particular proof has to be
  named. The value of the distribution does not depend on the proof. As explained on the page of
  `CyclicInductionSupercuspidalCuspFormMatchingStatement`, each conjugate is admissible, so the
  clause is not vacuous. For `k = 0` it repeats clause 4.
- The functions are compactly supported and the traces are taken over the whole group with
  `μH`, as in the Library's simple trace formulas.

## Use

In the simple trace formula comparison of Henniart–Herb (7.7, printed pp. 167–169), the local
function at one of the two special places is supported on the regular elliptic elements of `G`
whose image in `PGL_n` is strongly regular (7.3 (v), printed p. 164; its partner on `H`
satisfies 7.2 (v), printed p. 162), and its partner on `H` is given by Theorem 3.8 (i)
(printed p. 142; "the same technique shows", printed pp. 168–169). Elliptic support at one place
makes both geometric sides sums over elliptic classes, and the classes of `G(F)` that meet
`H(E)` are counted in 7.7 (printed p. 168), from the orbit formula of 3.10 (printed p. 144):
the `G(F)`-class of an elliptic element of `H(E)` that is regular in `G(F)` meets `H(E)` in
the disjoint union of the `d` `H(E)`-classes represented by its Galois conjugates. The
`G(F)`-class itself is larger than this intersection: for `F = ℚ`, `E = ℚ(√2)` and `H(E) = E^×`
acting by multiplication in the basis `(1, √2)`, the element `1 + √2` is the matrix
`[[1, 2], [1, 1]]`, and its conjugate `[[1, 4], [1/2, 1]]` by `diag(2, 1)` does not lie in
`H(E)`. The global product of the transfer factors is Lemma 7.4 (printed pp. 165–166). To
induce a given cuspidal representation `T` of `GL_m` over the global field `E` with supercuspidal components at two
places `w₀`, `w₁` above non-split places `v₀`, `v₁` (the Library statement
`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement`), the pair of
`CyclicInductionSupercuspidalCuspFormMatchingStatement` is used at `v₀` and the present pair,
with `τ = T_{w₁}`, at `v₁`, averaged over `F_{v₁}^×` when central characters are fixed. Clauses 4
and 5 give one and the same nonzero local trace at `v₁` on the components of `T` and of all its
conjugates. That the side of `H` of the comparison does not vanish is a global matter that the statement does not assert.

## Why it is true (sketch)

Let `S_τ = Σ_{k<d} Θ_{τ ∘ σ₀^k}`, where `Θ_ρ` is the character of `ρ`, a locally constant
function on the regular semisimple set of `H` that represents the distribution
`Character.distribution` on functions supported there (Harish-Chandra, cited by Henniart–Herb
3.9, printed p. 142). On regular elements, `Θ_{τ ∘ σ₀^k}(h) = Θ_τ(σ₀^k h)`, where `σ₀` acts
entrywise. Write `Res = restrictionEmbedding b m`, and let `H_G` be the set of `h ∈ H` such that
`Res h` is regular elliptic in `G`. By the remark above, `H_G` consists of regular elliptic
elements of `H`. Let `V ⊆ H_G` be the set of `h ∈ H_G` with `tr_E h ≠ 0` and
`tr_F (Res h) ≠ 0`, where `tr_F (Res h) = Tr_{E/F}(tr_E h)`. By the second consequence listed
under `IsProjectivelyStronglyRegular`, every `h ∈ V` satisfies the four conditions of clause 2.
The set `V` is open, since both traces are continuous and regular ellipticity is an open
condition on the characteristic polynomial (Krasner's lemma). It is stable under conjugation by
`H` and under `σ₀`, since `Res (σ₀ h)` is conjugate in `G` to `Res h` (by the matrix of `σ₀` in
the basis defined by `b`) and `tr_E (σ₀ h) = σ₀ (tr_E h)`.

1. **`σ₀` preserves `μH`.** `entrywiseAut σ₀ m` is an automorphism of the topological group
   `H` of order dividing `d`, so it multiplies `μH` by a positive number whose `d`-th power is
   `1`.
2. **A point where the sum of the conjugate characters does not vanish.** Choose `s ∈ ℂ` such
   that `τ_u = τ ⊗ |det|_E^{-s}` has unitary central character; `|det|_E` is `σ₀`-invariant, so
   `S_τ(h) = |det h|_E^{s} S_{τ_u}(h)`. Let `f_u` be a windowed, normalized conjugate
   coefficient of `τ_u` as in steps 2–3 of the sketch on the page of
   `CyclicInductionSupercuspidalCuspFormMatchingStatement`. By Schur orthogonality modulo the
   centre (Renard IV.3.3) and the averaging over `E^×/F^×`, `tr (τ_u ∘ σ₀^k)(f_u)` is `1` when
   `τ_u ∘ σ₀^k ≅ τ_u` (which holds for `k = 0`) and `0` otherwise; so
   `Σ_{k<d} tr (τ_u ∘ σ₀^k)(f_u) ≥ 1`. The orbital integrals of `f_u` vanish at the regular
   non-elliptic elements (Deligne–Kazhdan–Vignéras, Introduction §g and A.3.e (1)), so by the
   Weyl integration formula and the local integrability of characters this sum is an integral
   of `S_{τ_u}` against orbital integrals of `f_u` over the regular elliptic elements of `H`.
   Hence `S_{τ_u}` does not vanish at some regular elliptic `t`. Being locally constant, it does
   not vanish near `t`. In the elliptic torus `L^×` of `t`, `L = E[t]`, the elements that
   generate `L` over `F` are dense (their complement is a finite union of groups `K^×` of
   proper subfields, which have empty interior), and these are the elements of `H_G` in `L^×`.
   So there is `δ₀ ∈ H_G` with `S_τ(δ₀) ≠ 0`, and `S_τ` is constant on an open neighbourhood
   `N ⊆ H` of `δ₀`. Let `ε ∈ F` be so small that the matrix `δ_ε = δ₀ + ε` (a scalar shift)
   lies in `N`; this keeps `δ_ε` invertible, which a large shift need not do (for
   `m = d = 1`, `ε = −δ₀` gives `0`). Then `Res δ_ε = Res δ₀ + ε`, whose characteristic
   polynomial `P(X − ε)` is separable and irreducible when that of `Res δ₀` is, so
   `δ_ε ∈ H_G`; and `tr_E δ_ε = tr_E δ₀ + m ε`, `tr_F (Res δ_ε) = tr_F (Res δ₀) + m d ε`. As
   `F` has characteristic zero, each trace vanishes for at most one `ε`, while the admissible
   `ε` form a neighbourhood of `0` in `F`, an infinite set. So for some such `ε`,
   `δ = δ_ε` lies in `V` and `S_τ(δ) = S_τ(δ₀) ≠ 0`.
3. **The function `f`.** Choose a compact open neighbourhood `U ⊆ V` of `δ` on which every
   `Θ_τ ∘ σ₀^j`, `j < d`, is constant, and put `f = Σ_{j<d} 1_{σ₀^j(U)}`. It is a
   Schwartz–Bruhat function, supported in `V`, and `f ∘ σ₀ = f`. By step 1,
   `tr τ(f) = Σ_j ∫_{σ₀^j U} Θ_τ = μH(U) Σ_j Θ_τ(σ₀^j δ) = μH(U) S_τ(δ) =: a ≠ 0`, and for every
   `k`, `tr (τ ∘ σ₀^k)(f) = tr τ(f ∘ σ₀^{-k}) = tr τ(f) = a`. This gives clauses 2, 4 and 5.
4. **Compatibility.** `f` satisfies `IsKappaTransferCompatible` (condition (ii) of
   Henniart–Herb, Theorem 3.8, printed p. 142). Let `γ, γ' ∈ H` and `x ∈ G` with `Res γ` regular
   semisimple and `Res γ' = x⁻¹ (Res γ) x`.
   - If `Res γ` is not elliptic, neither is `Res γ'`. The `H`-orbits of `γ` and `γ'` then avoid
     `V`, which contains the support of `f`, so both orbital integrals vanish and the required
     identity holds. Here no normalizer argument is available: an element regular and not
     elliptic in `G` may be conjugate in `G` to elements of `H` that are not `H`-conjugate to
     any of its uniform Galois conjugates, since independent automorphisms may act on its
     irreducible blocks (Henniart–Herb 3.10, printed p. 144).
   - If `Res γ` is regular elliptic, its centralizer in the matrix algebra of `G` is the field
     `F[Res γ]` of degree `md`. It contains the image of `E` (scalars of `H`), and so does the
     centralizer `F[Res γ']` of `Res γ'`. Conjugation by `x` maps `F[Res γ]` onto
     `F[Res γ']`, hence the image of `E` onto a subfield of `F[Res γ']` isomorphic to `E`.
     Since `E/F` is Galois, that subfield is the image of `E`. So `x` normalizes the image of
     `E`, that is, `x` lies in the normalizer of `H` in `G`, and `x = y s^j` with `y ∈ H` and
     `s` the matrix of `σ₀`; then `γ'` is `H`-conjugate to a Galois conjugate `σ₀^i γ`. By Henniart–Herb,
     Lemma 4.3 and its Corollary (printed p. 148), `Δ^H_G(x⁻¹ γ x) = κ(det x) Δ^H_G(γ)` for
     such `x`, and by their Remark 4.4.2 (printed p. 149) the identity of
     `IsKappaTransferCompatible` reduces to `Λ^H(f, γ') = Λ^H(f, γ)`. This holds because
     `f ∘ σ₀ = f` and `σ₀` preserves `μH` and carries the centralizer measures into each
     other.
5. **The partner `φ`.** Part 2 of the Library theorem `cyclicInductionRegularTransfer`
   (Henniart–Herb, Theorem 3.8 (ii)) gives `φ₀`, supported in the regular semisimple set, with
   `AreKappaMatching … φ₀ f`. Identify the monic polynomials of degree `md` over `F` with
   `F^{md}`, and let `P_V` be the set of those that are separable and irreducible and have
   nonzero coefficient of `X^{md−1}`; it is open (Krasner's lemma), and every `g ∈ G` with
   characteristic polynomial in `P_V` is regular elliptic and, by its nonzero trace,
   projectively strongly regular. The characteristic polynomials of the elements `Res h`,
   `h ∈ supp f`, form a compact subset of `P_V`, so they lie in a compact open `C ⊆ P_V`. Put
   `φ = φ₀ · (1_C ∘ charpoly)`. It is a Schwartz–Bruhat function satisfying clause 1. Since
   `1_C ∘ charpoly` is invariant under conjugation, `Λ^G_κ(φ, γ) = 1_C(charpoly (Res γ)) ·
   Λ^G_κ(φ₀, γ)` for every `γ ∈ H` with `Res γ` regular semisimple. If
   `charpoly (Res γ) ∈ C`, this is `Λ^G_κ(φ₀, γ)`. Otherwise the `H`-orbit of `γ` avoids
   `supp f`, so `Λ^H(f, γ) = 0`, and both sides of the matching identity vanish. This gives
   clause 3.

## Sources

- G. Henniart and R. Herb, *Automorphic induction for `GL(n)` (over local non-archimedean
  fields)*, Duke Math. J. 78 (1995), 131–192, file
  `/home/taskhub/central-library/Henniart-Herb--Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)--1995.pdf`
  (printed page = PDF page + 130). §§3.1–3.6, printed pp. 139–141 (embedding, transfer factor,
  matching); Theorem 3.8, printed p. 142; 3.9, printed pp. 142–143 (characters on the regular
  set); 3.10, printed p. 144 (ellipticity in `H` and in `G`); Lemma 4.3, its Corollary and
  Remark 4.4.2, printed pp. 148–149 (behaviour of the transfer factor under the normalizer of
  `H`); 7.2 (v) and 7.3 (v), printed pp. 162–164 (strongly regular image in the projective
  group); 7.6, printed pp. 166–167 (averaging over the centre); 7.7, printed pp. 167–169 (the
  comparison and the elliptic test function at the second special place).
- P. Deligne, D. Kazhdan and M.-F. Vignéras, *Représentations des algèbres centrales simples
  `p`-adiques*, in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984,
  Introduction §g, printed pp. 36–37, and A.3.e (1), printed p. 54 (vanishing of the orbital
  integrals of supercuspidal coefficients off the elliptic set).
- D. Renard, *Représentations des groupes réductifs p-adiques*, IV.3.3, printed pp. 101–102
  (Schur orthogonality modulo a central subgroup with compact quotient).

## Derived content

The statement is formulated for this Library; the sources do not state it. Henniart–Herb (7.7)
take any function on `G` supported on regular elliptic elements with strongly regular image in
`PGL_n`, with central character, and its partner from Theorem 3.8; they prescribe no trace. The
present statement prescribes a given supercuspidal `τ`, asks for compactly supported functions
without central character (the form used by the Library's simple trace formulas) and for one
common nonzero trace on `τ` and its conjugates. It keeps the conditions in `PGL_n` and
`PGL_m` of 7.3 (v) and 7.2 (v), so that the averages over `F^×` of the two functions (7.6)
serve in the comparison with fixed central characters. The sketch derives the statement from
the cited results; the choice of `δ` through the sum of the conjugate characters is the one
described in the route of the paired page of
`Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesStatement`, and the shift by a
scalar `ε` that makes both traces nonzero, the compatibility argument of step 4 and the cut-off
by characteristic polynomials of step 5 are added here.

## Dependencies

`Langlands.BaseChange.KappaLift` (and through it `Langlands.BaseChange.CyclicInductionTransfer`,
`Langlands.BaseChange.TwistedCharacter` and `Langlands.Representation.Character.Basic`),
`Langlands.ClassFieldTheory.Local.Norms`, `Langlands.JacquetLanglands.RegularElliptic`,
`Langlands.Representation.Classification.Supercuspidal`, Mathlib's
`Mathlib.RepresentationTheory.Irreducible` and `Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure`
(for `AlgebraicClosure` in `IsProjectivelyStronglyRegular`).
