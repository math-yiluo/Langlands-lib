# Irreducible `κ`-twisted traces detect `κ`-orbital integrals on open sets of `GL_m(E)`

The module `Langlands.BaseChange.KappaRestrictionOrbitalDetectionStatement` states, as the
proposition `KappaRestrictionOrbitalDetectionStatement.{u, v, uV}`, the global step of the
density argument for `κ`-orbital integrals: if all `κ`-twisted traces of a Schwartz–Bruhat
function `φ` on `GL_{md}(F)` vanish on the irreducible admissible representations, then the
`κ`-orbital integrals of `φ` cannot be nonzero at every point of the image in `GL_{md}(F)` of a
nonempty open set of `GL_m(E)` consisting of regular semisimple elements. The module states
this and does not prove it.

## Notation (Library)

- `IsCyclicAlgebra σ d` (module `Langlands.BaseChange.Norm`): `E` is a finite reduced
  `F`-algebra of dimension `d`, `σ` has order `d` and the fixed points of `σ` are `F`. Here `E`
  is a field, so `E/F` is a cyclic extension of degree `d` with generator `σ`.
- `LocalClassField.normSubgroup F E` (module `Langlands.ClassFieldTheory.Local.Norms`): the
  subgroup `N_{E/F}(E^×)` of `F^×`.
- `restrictionEmbedding b m : GL_m(E) →* GL_{md}(F)` (module
  `Langlands.BaseChange.CyclicInductionTransfer`): Henniart–Herb's embedding (their 3.1),
  induced by the identification of `E` with `F^d` through the `F`-basis `b` of `E`.
- `IsKappaIntertwiner κ π A` (module `Langlands.BaseChange.KappaLift`): `A ≠ 0` and
  `π(g) ∘ A = κ(det g) · (A ∘ π(g))` for every `g`; that is, `A` is a nonzero intertwiner from
  `(κ ∘ det) ⊗ π` to `π`.
- `twistedDistribution μ π hπ A φ` (module `Langlands.BaseChange.TwistedCharacter.Basic`): the
  trace of the finite-rank operator `π(φ) ∘ A`, where `π(φ) = ∫ φ(g) π(g) dμ(g)`.
- `IsAdmissible π`: `π` is smooth with finite-dimensional spaces of fixed vectors under open
  subgroups. `Representation.IsIrreducible` is Mathlib's irreducibility predicate.
- `IsRegularSemisimple γ` (module `Langlands.JacquetLanglands.RegularElliptic`): the
  characteristic polynomial of `γ` is separable. `glCentralizer γ` (module
  `Langlands.BaseChange.OrbitalIntegral`): the centralizer of `γ` in `GL_n(F)`.
- `IsCompatible (glCentralizer γ) μ μγ νγ` (namespace `Langlands.QuotientIntegration`): `νγ`
  is a nonzero, regular, right-invariant measure on the quotient `glCentralizer γ \ GL_n(F)`
  satisfying the Weil formula with `μ` and `μγ`.
- `kappaOrbitalIntegral κ γ νγ f` (module `Langlands.BaseChange.CyclicInductionTransfer`):
  Henniart–Herb's `κ`-orbital integral `∫_{G_γ\G} f(g⁻¹ γ g) κ(det g) dνγ(g)` when `κ ∘ det` is
  trivial on the centralizer `G_γ`, and `0` otherwise.
- `SchwartzBruhat (GeneralLinear n F)` (namespace `Langlands.HarmonicAnalysis`): locally
  constant compactly supported functions `GL_n(F) → ℂ`.

## Statement

The universes are `u` for the field `F`, `v` for the field `E` and `uV` for the spaces of the
representations of the hypothesis.

Let `F : Type u` be a nonarchimedean local field of characteristic zero and `E : Type v` a
nonarchimedean local field that is a finite-dimensional `F`-algebra with its module topology,
with `σ : E ≃ₐ[F] E` such that `IsCyclicAlgebra σ d`. Let `m > 0`, `b : Module.Basis (Fin d) F E`
an `F`-basis of `E`, and `κ : Fˣ →* Circle` a continuous character with kernel
`LocalClassField.normSubgroup F E`. The statement introduces the instances `T2Space`,
`LocallyCompactSpace` and `TotallyDisconnectedSpace` on `GL_{md}(F)` (lemmas
`LocalFieldTopology.generalLinear_*`) and the Borel σ-algebra on `GL_{md}(F)`. Let `μ` be a Haar
measure and `φ` a Schwartz–Bruhat function on `GL_{md}(F)`.

Assume `twistedDistribution μ π hπ A φ = 0` for every complex vector space `V : Type uV`, every
`π : Representation ℂ (GeneralLinear (m * d) F) V` with `hπ : IsAdmissible π` and
`π.IsIrreducible`, and every `A` with `IsKappaIntertwiner κ π A`.

Then for every open nonempty set `U ⊆ GL_m(E)` such that `restrictionEmbedding b m h` is
regular semisimple for every `h ∈ U`, it is not the case that for every `h ∈ U`, every Haar
measure `μ'` on `GL_{md}(F)`, every right-invariant Haar measure `μh` on the centralizer of
`γ = restrictionEmbedding b m h` and every quotient measure `νh` compatible with `μ'` and `μh`,

`kappaOrbitalIntegral κ γ νh φ ≠ 0`.

The hypothesis concerns all irreducible admissible representations, not only the tempered ones:
the local components of the cuspidal automorphic representations met in the global argument are
irreducible and unitary, but are not known to be tempered. The conclusion is stated for open
sets of `GL_m(E)` rather than at a single point, because the global argument produces a global
element close to a prescribed local one, not equal to it.

## Sources and correspondence

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples `p`-adiques*, in
  Bernstein–Deligne–Kazhdan–Vignéras, *Représentations des groupes réductifs sur un corps local*
  (1984), `bdkv-1984-representations-local-field`, SHA-256
  `c1a4b4bd79575b5b41c15e1dacaf9a8094bd05c189efed06e27c62a64d22fcc3`, A.2.a–d, printed
  pp. 45–49. Their Theorem A.2.a (untwisted, for a connected reductive group over a
  nonarchimedean local field) says that a function whose traces vanish on all irreducible
  representations has vanishing orbital integrals at every regular element; Variante 1
  replaces the irreducible representations by the tempered ones. A.2.c–d prove the variant
  with a central character by a global argument: globalize the local data at a place `v`, choose
  a place `v₁` with a coefficient of a cuspidal representation, a place `v₂` with a function
  supported on the regular elliptic set, use that orbital integrals are locally constant on the
  regular set to find a global elliptic element close to the given regular element where the
  product of the local orbital integrals is nonzero, isolate its class by the choice of the
  test functions outside `S = {v, v₁, v₂}` (product formula), and compare both sides of the
  simple trace formula. The statement here is the `κ`-twisted analogue of this argument at the
  regular elements of `GL_{md}(F)` coming from `GL_m(E)`, with the open-set form of the
  conclusion.
- Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme
  fondamental*, Canad. J. Math. 43 (1991),
  `waldspurger-1991-integrales-orbitales-tordues-lemme-fondamental`, SHA-256
  `7062af2fff5b23d7d215c7ce9fcdf01741867ddd9cabf2ba07b130263aa2fab1`, Lemme III.1 and its
  proof, printed pp. 858–859. The lemma, with `ε` for the character called `κ` here, concludes
  from the vanishing of the traces `tr(A^ε_π ∘ π(f))` at the tempered irreducible `π ≅ (ε ∘ det) π`
  that the `ε`-orbital integrals vanish at the elements of `H = GL_m(E)` that are regular in
  `G = GL_{md}(F)`. The proof says the argument of Deligne–Kazhdan–Vignéras can be adapted to
  this situation. Waldspurger assumes that `E/F` is unramified (Introduction, printed p. 852,
  and II 1, printed p. 856); the statement here allows `E/F` to be ramified.
- Henniart, *On the local Langlands conjecture for `GL(n)`: the cyclic case*, Ann. of Math.
  123 (1986), `henniart-1986-cyclic`, SHA-256
  `096fba993b7368b1af9f7cc1f0c053e5436ba447f291c2acd402f058eb44b0ba`, 5.19–5.20, printed
  pp. 174–177. Two characters occur there and must be kept apart: the twisting character `ε`
  of `F^×` (called `κ` here) and the central character, which Henniart writes `ω` (it is
  unrelated to the global weight `ω` of the sketch below). In 5.18, printed p. 174, `C_c(G, ω)`
  is the space of locally constant functions `f` on `G = GL_n(F)` that are compactly supported
  modulo the centre `Z` and satisfy `f(zg) = ω(z)⁻¹ f(g)` for `z ∈ Z`. For such `f` and a
  representation `π` with central character `ω`, the operator `π(f)` is the integral over
  `Z \ G`. In 5.19, printed p. 175, `ε` has order `n` and may be ramified, and `π` is any
  irreducible admissible representation of `GL_n(F)` with central character `ω` and
  `π ≅ (ε ∘ det) π`. Henniart takes a nonzero `A_π` with `A_π ∘ π(g) = ε(det g) π(g) ∘ A_π` and
  considers the distribution `f ↦ tr(π(f) ∘ A_π⁻¹)` on `C_c(G, ω)`. The operator `A_π⁻¹`
  satisfies `π(g) ∘ A_π⁻¹ = ε(det g) A_π⁻¹ ∘ π(g)`, which is the intertwining relation of
  `IsKappaIntertwiner`. The lemma of 5.19, printed pp. 175–176, concerns supercuspidal `π`
  induced from a representation `ρ` of the kernel `G_ε` of `ε ∘ det`, and the function
  `f = h^∨` for a coefficient `h` of `ρ` with `h(1) = 1`, extended by zero outside `G_ε`. In
  5.20, printed pp. 176–177, he assumes that the extension defined by `ε` is unramified of
  degree `n` and that `ω` is unramified. He takes a supercuspidal `π` with central character `ω`
  induced from a representation `τ` of `Z · GL_n(O_F)` that is very cuspidal of level one in the
  sense of Carayol, and shows that for a suitable coefficient `h` of `τ`, extended by zero, the
  function `f = h^∨` satisfies `f(1) = 1` and has a nonzero `ε ∘ det`-weighted orbital integral
  at a suitable regular element of the unramified elliptic torus of degree `n`. These are the
  kinds of local twisted traces and weighted orbital integrals that the global argument
  compares. The statement here concerns arbitrary Schwartz–Bruhat functions, which are
  compactly supported on `GL_{md}(F)` and carry no central character, and all irreducible
  admissible representations.

The statement is derived: it is the `κ`-twisted form, restricted to the elements of
`GL_m(E)`, of the global step A.2.c–d of Deligne–Kazhdan–Vignéras. No source prints it in this
form.

## Why it is true (sketch)

The following outline is explanation only; the module proves nothing. Write `n = md` and
`G = GL_n`.

Suppose that `U` is a nonempty open set of `GL_m(E)` with `restrictionEmbedding b m h` regular
semisimple and its `κ`-orbital integral nonzero for every `h ∈ U`.

1. *Globalization.* Choose a number field `k` with a finite place `v₀` such that `k_{v₀} ≅ F`,
   a cyclic extension `ℓ/k` of degree `d` with a single place above `v₀` and `ℓ_{v₀} ≅ E`, and a
   Hecke character `κ'` of `k^× \ 𝔸_k^×` trivial on the norms from `𝔸_ℓ^×` (so attached to
   `ℓ/k` by class field theory) with `κ'_{v₀} = κ`. Put `ω = κ' ∘ det` on `G(𝔸_k)`; it is
   trivial on `G(k)`. Since `κ'^d = 1`, at each archimedean place `w` the character `κ'_w` is
   trivial on the identity component of `k_w^×`. Hence `ω_w` is trivial on the identity
   component `G(k_w)⁰` and on the positive central subgroup `A⁺` of the trace formula (the
   positive real scalars at the archimedean places, with trivial finite components). At each
   finite place `v`, `ω_v` is trivial on a compact open subgroup.
2. *The cuspidal place and the elliptic place.* Choose finite places `v₁ ≠ v₂`, different from
   `v₀`, inert and unramified in `ℓ`. At `v₁`, `κ'_{v₁}` is unramified of order `d`, which
   divides `n`. Choose a compactly supported locally constant function `f_{v₁}` on `G(k_{v₁})`
   with vanishing constant terms and nonzero `κ'_{v₁}`-orbital integrals on a nonempty open set
   `U₁` of regular elliptic elements on whose centralizers `κ'_{v₁} ∘ det` is trivial (for
   instance the character of a cuspidal representation of `GL_n` of the residue field, inflated
   to `GL_n(O_{v₁})` and extended by zero, with `U₁` the set of elements of `GL_n(O_{v₁})` whose
   reduction is conjugate to a fixed generator of the degree-`n` extension of the residue field
   at which that character is nonzero). At `v₂`, let `U₂` be the set of elements of
   `GL_m(ℓ_{v₂})` whose image in `G(k_{v₂})` is regular elliptic. It is open, and it is
   nonempty: it contains multiplication by a generator over `k_{v₂}` of a field extension of
   degree `m` of `ℓ_{v₂}`.
3. *A global element.* An element of `U₁` has its centralizer in the kernel of
   `κ'_{v₁} ∘ det`. By local class field theory, as in Henniart–Herb, *Automorphic induction for
   `GL(n)`*, Duke Math. J. 78 (1995), end of 3.9 (`henniart-herb-1995-induction`, SHA-256
   `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`, printed pp. 143–144),
   each field factor of the algebra generated by such an element then contains
   `ℓ_{v₁}`, and the element is conjugate to an element of the image of `GL_m(ℓ_{v₁})` under
   restriction of scalars. `κ`-orbital integrals change only by the nonzero factor `κ(det x)`
   under conjugation by `x`; this also absorbs the change of basis between `b` and the
   `k`-basis of `ℓ` used for restriction of scalars from `ℓ` to `k`. Weak approximation in
   `GL_m(ℓ)` therefore gives `γ ∈ GL_m(ℓ)` with components in `U` at `v₀`, in the open preimage
   in `GL_m(ℓ_{v₁})` of a conjugate of `U₁` at `v₁`, and in `U₂` at `v₂`. Its image in `G(k)`,
   still written `γ`, has nonzero local `κ'`-orbital integrals of `φ` at `v₀` and of `f_{v₁}` at
   `v₁` and is regular elliptic at `v₂`. Then `K = k[γ]` is a field of
   degree `n`. It contains `ℓ`, because the scalars `ℓ` commute with `γ` and the centralizer of
   the regular element `γ` in `M_n(k)` is `k[γ]`. The centralizer `G_γ` is `Res_{K/k} G_m`, on
   which `det` is `N_{K/k} = N_{ℓ/k} ∘ N_{K/ℓ}`; so `ω` is trivial on `G_γ(𝔸_k)` and each `ω_v`
   is trivial on `G_γ(k_v)`.
4. *Local test functions with a fixed phase.* Let `S` be a finite set of places containing
   `v₀`, `v₁`, `v₂`, the archimedean places, the places ramified in `ℓ`, and the finite places
   where `γ ∉ G(O_v)` or the discriminant of the characteristic polynomial of `γ` is not a unit.
   The orbit map `G_γ(k_v) \ G(k_v) → G(k_v)` of the regular semisimple element `γ` is a
   homeomorphism onto its closed image; so if `x⁻¹ γ x` is close enough to `γ`, then `x` lies
   in `G_γ(k_v) · W` for a prescribed neighbourhood `W` of `1`. Put `f_{v₀} = φ` (through
   `k_{v₀} ≅ F`) and take `f_{v₁}` from step 2. At a finite `v ∈ S` other than `v₀` and `v₁`,
   let `f_v` be the characteristic function of `γ K_v` for a compact open subgroup `K_v`
   small enough that every `x` with `x⁻¹ γ x ∈ γ K_v` lies in `G_γ(k_v) · W_v`, where `W_v` is
   an open subgroup on which `ω_v` is trivial; at `v₂` also take `γ K_{v₂}` inside the regular
   elliptic set. At a finite `v ∉ S`, let `f_v` be the characteristic function of `G(O_v)`
   (one such place is changed in step 6). At each archimedean place `w`, choose nonnegative
   smooth compactly supported functions `α_w` and `α'_w`, positive at `1` and at `γ` respectively,
   with supports so small that every `x` with `x⁻¹ (aγ) x ∈ supp α_w · supp α'_w` for a positive
   real scalar `a` lies in `G_γ(k_w) · G(k_w)⁰` (the determinant forces `a` close to `1`, and
   then the orbit map applies). Then the `ω_v`-weighted orbital integral of `f_v` at `γ` is
   nonzero at every finite place `v`. At `v₀` this is the hypothesis on `U`, and at `v₁` it
   holds by step 2. At the other finite `v ∈ S` the weight is `1` at every contributing
   conjugator, so the integral is a positive volume. At `v ∉ S` the lattices `x · O_v^n` stable
   under `γ` are modules over the maximal order `O_v[γ]` of `k_v[γ]`, hence of the form
   `t · O_v^n` with `t ∈ k_v[γ]^×`. Thus the contributing `x` lie in `G_γ(k_v) G(O_v)`, where
   the weight is `1` (`κ'_v` is unramified), and the integral is a positive volume, equal to `1`
   for the usual normalizations.
5. *The convolution test and its positive average.* Let `K'` be a compact open subgroup of
   `G(𝔸_{k,f})` such that the finite tensor `f_f = ⊗_{v ∤ ∞} f_v` is left and right
   `K'`-invariant. Put `f₁ = α ⊗ vol(K')⁻¹ 1_{K'}` and `f₂ = α' ⊗ f_f`, with `α = ⊗_w α_w` and
   `α' = ⊗_w α'_w`, and `f = f₁ * f₂`. Then `f` is the tensor of the `f_v` at the finite places
   and of `α_w * α'_w` at the archimedean places. Each `α_w * α'_w` is nonnegative, positive at
   `γ` and supported in `supp α_w · supp α'_w`. The Library's weighted simple trace formula
   `GeneralLinearSimpleWeightedTraceFormulaStatement` applies to `f₁`, `f₂` and `ω`. The
   cuspidal integrated actions of `f₁` and `f₂` are Hilbert–Schmidt by the Library theorem
   `generalLinearTensorCuspidalHilbertSchmidt_of_pos`. The integrals of `f₂` along the unipotent
   radicals of the proper rational parabolics vanish, because the local factor `f_{v₁}` has
   vanishing constant terms. Every point of the support of `f` is regular elliptic at `v₂`. The
   geometric side involves the positive average `f¹(y) = ∫_{A⁺} f(a y) da` on the norm-one
   group `G(𝔸_k)¹`. Since `A⁺` is central and contained in `G_γ(𝔸_k)`, the quotient
   `G_γ(𝔸_k)¹ \ G(𝔸_k)¹` identifies with `G_γ(𝔸_k) \ G(𝔸_k)`. With product measures the
   `ω`-weighted orbital integral of `f¹` at `γ` is therefore
   `∫_{A⁺} (∏_{v ∤ ∞} O_{ω_v}(f_v, γ)) · (∏_{w | ∞} O_{ω_w}(α_w * α'_w, aγ)) da`,
   where `O_{ω_v}(f_v, y) = ∫_{G_y(k_v) \ G(k_v)} ω_v(x) f_v(x⁻¹ y x) dx`. The finite product does
   not depend on `a`, because `a` has trivial finite components, and it is nonzero by step 4.
   At an archimedean place the weight is `1` at every contributing conjugator, so
   `O_{ω_w}(α_w * α'_w, aγ) ≥ 0` for every `a`, with strict inequality for `a` close to `1`.
   Hence the `A⁺`-integral is positive. Compatible measures differ from the product measures by
   positive constants, so the weighted orbital integral of `f¹` at `γ` is nonzero for all of
   them. The single sign of the archimedean weight is essential here. For a test with an
   archimedean factor of both signs, the average over `A⁺` can vanish although the orbital
   integral at `γ` itself does not.
6. *A compact support bound and isolation.* Fix all the choices above except at one
   auxiliary finite place `v₃ ∉ S` split completely in `ℓ` (Chebotarev). Then `κ'_{v₃} = 1`.
   The support of `f` lies in the compact set `Ω` whose archimedean component is
   `supp α · supp α'` and whose finite component is `supp f_f`. Below, `f_{v₃}` is only
   replaced by the characteristic function of a smaller set, so `f` stays supported in `Ω`.
   The Library theorem `positiveAverageOrbitSupport` (module
   `Langlands.TraceFormula.PositiveAverageOrbitSupport`) gives a compact set `Ω¹` of the
   norm-one group `G(𝔸_k)¹` containing the support of the positive average of every test
   supported in `Ω`. Moreover, each point of `Ω¹` where such an average is nonzero has the
   finite components of a point of the support of the test. Let `q ∈ G(k)` with
   `f¹(x⁻¹ q x) ≠ 0` for some `x ∈ G(𝔸_k)¹`. The coefficients of the characteristic
   polynomial of `q` lie in `k` and in the compact image of `Ω¹` under the continuous,
   conjugation-invariant coefficient map to `𝔸_k^n`. Since `k` is discrete in `𝔸_k`, only
   finitely many characteristic polynomials occur. The component of `x⁻¹ q x` at `v₂` lies in
   the support of `f_{v₂}`, so `q` is regular elliptic at `v₂`. Its characteristic polynomial
   is then irreducible and separable over `k` and determines the `G(k)`-conjugacy class of `q`.
   This gives finitely many rational classes `[γ], [q₂], …, [q_r]`. Their characteristic
   polynomials differ from that of `γ` in `k`, hence in `k_{v₃}`. Now replace `f_{v₃}` by the
   characteristic function of `γ K_{v₃}`, for a compact open subgroup `K_{v₃} ⊆ G(O_{v₃})`
   small enough that no element of `γ K_{v₃}` has the characteristic polynomial of one of
   `q₂, …, q_r`. Shrink `K'` at `v₃` so that `f_f` stays `K'`-bi-invariant. The new local
   factor is nonnegative with value `1` at `γ`, and `ω_{v₃} = 1`, so its orbital integral at
   `γ` is positive and step 5 still applies. A rational `q` as above now has a `v₃`-component
   conjugate to an element of `γ K_{v₃}`, so it is `G(k)`-conjugate to `γ`. The Library module
   `Langlands.TraceFormula.CyclicEllipticDetection` carries out the same compact support bound
   and isolation for traces twisted by an automorphism.
7. *Trace formula.* The geometric side of the weighted trace formula for `f` and `ω` therefore
   has a single term: a finite positive volume of `G_γ(k) \ G_γ(𝔸_k)¹` times the nonzero
   `ω`-weighted orbital integral of `f¹` at `γ` from step 5. Its spectral side is the trace of
   `R(f) ∘ M_ω`, where `M_ω` is multiplication by `ω`. Since the radical integrals of `f₂`
   vanish, `R(f)` has range in the cuspidal subspace, which `M_ω` preserves, so the trace is
   taken on the cuspidal spectrum. `M_ω` satisfies `R(g) ∘ M_ω = ω(g) · M_ω ∘ R(g)`, so it maps
   the space of a cuspidal representation `Π` onto that of `ω ⊗ Π`. By multiplicity one, only
   the `Π ≅ ω ⊗ Π` contribute. Each contributes, by the tensor product theorem, a product of
   local twisted traces `tr(Π_v(f_v) ∘ A_v)` with nonzero local intertwiners `A_v` satisfying
   `Π_v(g) ∘ A_v = ω_v(g) · A_v ∘ Π_v(g)`. The factor at `v₀` is a `κ`-twisted trace of `φ` at
   the irreducible admissible representation `Π_{v₀}`, hence zero by the hypothesis. The
   hypothesis is applied to a realization of `Π_{v₀}` on a space in `Type uV`, and with the Haar
   measure `μ`, which differs from the local factor of the adelic measure by a positive
   constant. The two sides contradict each other.
