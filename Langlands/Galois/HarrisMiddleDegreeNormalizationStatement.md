# The arithmetic normalization of a middle-degree multiplicity space

The module `Langlands.Galois.HarrisMiddleDegreeNormalizationStatement` states the last,
purely Galois-theoretic step of the geometric endpoint
`HarrisEvenGeometricMultiplicityStatement` of Harris's Theorem 1.2 with multiplicity. The
geometric construction (Clozel's transfer to a unitary similitude group and Kottwitz's
computation of the middle-degree cohomology of its Shimura varieties) produces a continuous
representation `W` of `Gal(Ē/E)` over a completion `K_λ` of a number field `K`, the
Hecke multiplicity space of a finite adelic representation `π_f` in the middle degree.
Its Euler polynomial at almost every place `w` is the reverse of `P_w^a`, where the roots of
`P_w` are the Satake parameters of the cuspidal class multiplied by
`q_w^{(n-1)/2} μ_w(ϖ_w)` for an algebraic Hecke character `μ` (`n = r + 1`). Removing
the factor `μ_w(ϖ_w)` by a twist and extending the coefficients to `ℚ̄_ℓ` gives the
representation in Clozel's arithmetic normalization required by the endpoint.

The module contains three propositions, none of them proved in it:

- `GaloisCoefficientExtensionStatement`, the extension of the coefficients of a continuous
  Galois representation;
- `HarrisMiddleDegreeNormalizationStatement`, the normalization itself;
- `HarrisMiddleDegreeNormalizationReductionStatement`, the implication from the
  coefficient extension to the normalization.

## `GaloisCoefficientExtensionStatement`

For a number field `K`, topological fields `L` and `M` (topological rings that are
fields) and a continuous ring homomorphism `f : L → M`: every
`A : Objects K L` (a continuous finite-dimensional representation of the absolute Galois
group of `K` over `L`, with carrier in the universe `uV`) has a
`B : Objects K M`, with carrier in the universe `max uM uW`, such that

- `B` has the same dimension as `A`, and
- at every finite place `v` of `K` and for every `P ∈ L[X]`, if `A` has Euler polynomial
  `P` at `v` (`HasEulerPolynomialAt A v P`: `A` is unramified at `v` and the reversed
  characteristic polynomial of a lift of geometric Frobenius is `P`), then `B` has Euler
  polynomial `f(P)` at `v`.

The representation `M ⊗_{L,f} A`, with `g` acting by `1 ⊗ A(g)`, is such a `B`: its
action is continuous because `End_L(A) → End_M(M ⊗_L A)` is `L`-linear between
finite-dimensional spaces with their module topologies and `f` is continuous, it is
unramified wherever `A` is, and the characteristic polynomial of `1 ⊗ A(g)` is the image
under `f` of that of `A(g)`. Choosing a basis identifies it with an action on `M^d`
(`d = dim A`), whose carrier lies in the universe of `M` and lifts to any larger one; this
is why the carrier universe of `B` is free (`max uM uW`) and independent of that of `A`.
The finite-dimensional extension of coefficients without continuity is
`Langlands.FiniteRepresentation.extendCoefficients` in
`Langlands.Weil.Representation.CoefficientExtension`.

## `HarrisMiddleDegreeNormalizationStatement`

Variables:

- `E` a CM number field (in `Type`) with compact adele quotient `𝔸_E / E` (the standing
  hypothesis under which the Library's cuspidal classes are defined), `r : ℕ` and `c` a
  cuspidal class of `GL_{r+1}` over `E`;
- `s` a spectrum attached to `c` (`HasSpectralSystem.{0, uW} c s`: `s` is the spectral
  system of a spectral presentation of a realization of `c`, with local factors in the
  universe `uW`), with exceptional finite set `s.exceptional` and eigenvalues
  `s.eigenvalues w hw` (a multiset of `r + 1` nonzero complex numbers `tᵢ`) at each
  finite place `w ∉ s.exceptional`;
- `K` a number field with a ring homomorphism `j : K → ℂ`, and `μ` an algebraic Hecke
  character of `E` (`Harris.IsAlgebraic μ`);
- `ℓ` a prime and `ιℓ : ℂ ≅ ℚ̄_ℓ` a ring isomorphism (`ℚ̄_ℓ` is `PadicAlgCl ℓ`, the
  algebraic closure of `ℚ_ℓ` equipped with the extended `ℓ`-adic norm; it is not
  completed);
- `λ` a finite place of `K` and a continuous ring homomorphism `f : K_λ → ℚ̄_ℓ` with
  `f(x) = ιℓ(j(x))` for every `x ∈ K` (`K` embedded in `K_λ` by
  `NumberField.FinitePlace.embedding λ`, which is `algebraMap K K_λ`);
- `a : ℕ` with `a > 0`, and `W : Objects E K_λ` with carrier in the universe `uA`.

Hypothesis: for all but finitely many finite places `w` of `E`, if `w ∉ s.exceptional`,
there is `P ∈ K[X]` such that

1. for every uniformizer `ϖ` of `E_w` (a unit of `E_w` of valuation `exp(−1)`), the
   multiset of complex roots of `j(P)` is the multiset of
   `q_w^{r/2} · μ_w(ϖ) · tᵢ`, the `tᵢ` running over `s.eigenvalues w`, with `q_w` the
   cardinality of the residue field of `w` and `μ_w` the local component of `μ` at `w`;
2. `W` has Euler polynomial at `w` equal to the reverse of the image of `P^a` in
   `K_λ[X]`.

Conclusion: there is `R : Objects E ℚ̄_ℓ`, with carrier in the universe `uV`, of
dimension `a (r + 1)` with `IsClozelAssociatedAt.{0, 0, uV, uW} c ιℓ R a`: some spectrum
`s'` attached to `c` through a presentation with local factors in the universe `uW`
satisfies, at all but finitely many finite places `w ∉ s'.exceptional`, that `R` is
unramified at `w` with Euler polynomial `ιℓ((∏ᵢ (1 − q_w^{r/2} tᵢ X))^a)`, the `tᵢ` now
the eigenvalues of `s'` at `w`; that is, `L(R_w, s) = L(c_w, s − r/2)^a`.

No monicity is assumed of `P`; it is not needed. Since the roots in 1 are nonzero, the
constant coefficient of `P` is nonzero, so the equality of reversed polynomials in 2 forces
the characteristic polynomial of geometric Frobenius on `W` to be the image of `P^a`;
in particular `dim W = a (r + 1)` and the leading coefficient of `P` is an `a`-th root of
unity, whose power does not affect the roots. The dimension of `W` is not a hypothesis:
it is determined at any one place where the hypothesis holds.

The two scalars `q_w^{r/2}` and `μ_w(ϖ)` in 1 are those of the matching clause of the
Library's `RightFrame.IsClozelSimilitudeTransfer` (module
`Langlands.Shimura.PEL.RightFrame.HarrisClozelSimilitudeTransferStatement`), and the
Euler polynomial in 2 is the form in which
`RightFrame.CMHarrisKottwitzRegularMiddleDegreeStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularStatement`) describes the
middle-degree Hecke multiplicity space; the statement is shaped so that these two can be
fed into it.

## `HarrisMiddleDegreeNormalizationReductionStatement`

`GaloisCoefficientExtensionStatement.{0, 0, 0, uA, uV}` implies
`HarrisMiddleDegreeNormalizationStatement.{uV, uW, uA}`. The other input of the argument,
the adic avatars of algebraic Hecke characters, is the Library theorem
`algebraicHeckeCharacterAvatar` (module `Langlands.Galois.AlgebraicHeckeCharacterAvatarProof`,
proving `AlgebraicHeckeCharacterAvatarStatement`), so it is not a hypothesis of the
reduction. The universe arguments match: the
coefficient extension is applied to `W` (carrier universe `uA`) along `f : K_λ → ℚ̄_ℓ`
and gives a carrier in `max 0 uV = uV`, the universe of `R`.

The intended argument:

1. **A `ℚ̄_ℓ`-valued avatar of `μ`.** `algebraicHeckeCharacterAvatar` gives a
   number field `L` with `ι : L → ℂ`, a finite set `S` of places of `E`, values
   `a_v ∈ L^×` and, for every finite place `λ'` of `L`, a continuous character
   `ψ_{λ'}` of `Gal(Ē/E)` with values in `L_{λ'}^×` such that at every `v ∉ S`, `μ` is
   unramified at `v`, `μ_v(π) = ι(a_v)` for some uniformizer `π`, and, when the residue
   characteristics of `v` and `λ'` differ, `ψ_{λ'}` is unramified at `v` with value
   `a_v` at every lift of geometric Frobenius (`IsUniformHeckeAvatar`). The Library's
   `exists_compatibleCoefficientCompletionEmbedding` (module
   `Langlands.Galois.CoefficientIdentification`), applied to `ιℓ⁻¹` and `ι`, gives a
   place `λ'` of `L` above `ℓ` and a continuous `f' : L_{λ'} → ℚ̄_ℓ` with
   `f'(x) = ιℓ(ι(x))` on `L`. Then `ψ = f' ∘ ψ_{λ'}` is a continuous `ℚ̄_ℓ^×`-valued
   character, unramified at almost every `w`, with value `ιℓ(μ_w(ϖ))` at geometric
   Frobenius for every uniformizer `ϖ`: since `μ` is unramified at `w`, `μ_w` is trivial
   on the units of the valuation ring of `E_w`; the quotient of two uniformizers lies in
   that group, so all uniformizers give the same value (the Library theorem
   `HeckeCharacter.finiteComponent_eq_of_valued_eq`).
2. **Extension of coefficients.** The coefficient extension applied to `W` and `f` gives
   `B` over `ℚ̄_ℓ` with Euler polynomial `f(rev(P^a)) = rev(ιℓ(j(P))^a)` at almost
   every `w`.
3. **Twist.** `R = B ⊗ ψ⁻¹` (the Library's `twist`, module
   `Langlands.Galois.CyclotomicTwist`). At a place `w` where the hypothesis, the avatar
   and the coefficient extension all apply, geometric Frobenius acts on `R` with
   eigenvalues `ιℓ(q_w^{r/2} μ_w(ϖ) tᵢ) · ιℓ(μ_w(ϖ))⁻¹ = ιℓ(q_w^{r/2} tᵢ)`, each with
   multiplicity `a`, so the Euler polynomial of `R` at `w` is
   `ιℓ((∏ᵢ (1 − q_w^{r/2} tᵢ X))^a)`, which is `ιℓ(clozelEulerPolynomial(tᵢ, 1, q_w)^a)`
   since `((r + 1) − 1)/2 = r/2`. With `s' = s`, this is `IsClozelAssociatedAt`; the
   dimension `a (r + 1)` is that of `W`, computed above.

This follows Clozel's construction in the proof of Théorème 5.3. There, (5.31) (printed
p. 141) computes the local parameter matrix `φ_w(τ_p)(Frob_w)`, composed with the
representation `r` of (5.9), as `r^T(Frob_w) q_w^{(n−1)/2} α_{E,w}(ϖ_w)`. Kottwitz's
polynomial `P(τ_p, E_w)` is by (5.10) (printed p. 136) the characteristic polynomial of
that matrix multiplied by a further factor `q_w^{(n−1)/2}`, that is, of
`q_w^{n−1} r^T(Frob_w) α_{E,w}(ϖ_w)`. By (5.2)–(5.3) (printed p. 131),
`r^T(Frob_w) = q_w^{(1−n)/2} t_w` with `t_w` the Hecke matrix, so the roots of
`P(τ_p, E_w)` are the Satake parameters `tᵢ` multiplied by `q_w^{(n−1)/2} α_{E,w}(ϖ_w)`;
this is the scalar of clause 1, with `n − 1 = r`. On printed p. 142 Clozel obtains
`P(Frob_w, W^{n−1}) = P(τ_p, E_w)^a` (from (5.12)) and writes the compatible system of the
theorem as `W^{n−1} ⊗ α_E`, with `α_E` viewed as a Galois character by class field theory
and the coefficient field enlarged by the values of `α_E`. In the Library's convention,
where the avatar of `μ` takes the value `μ_w(ϖ)` at geometric Frobenius, the character by
which the multiplicity space is twisted is the inverse avatar `ψ⁻¹`: its value at
geometric Frobenius is the inverse of the scalar `μ_w(ϖ)` occurring in the roots.

Over a totally real field Clozel's abelian character is an Artin character (printed
p. 141). In the CM case of §5.3, when Clozel's parity integer `P` of (5.33) is odd, his
character `χ` is not an Artin character and the coefficient system has weight one
(printed pp. 143–144); the abelian correcting character then need not be of finite order,
and the twist uses the `ℓ`-adic avatar of an algebraic Hecke character, as provided by
`algebraicHeckeCharacterAvatar`. The Library statement takes Clozel's `α_{E,w}(ϖ_w)` to be
the value of the Hecke character `μ` of the matching clause.

## Sources

- L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
  autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145: (5.2)–(5.3), printed p. 131
  (the normalization `r^T(Frob_v) = q_v^{(1−n)/2} t_v`); (5.10), printed p. 136 (Kottwitz's
  polynomial `P(τ_p, E_w)` as the characteristic polynomial of the parameter matrix times
  `q_w^{(n−1)/2}`); (5.29)–(5.31), printed p. 141 (the parameter matrix
  `r^T(Frob_w) q_w^{(n−1)/2} α_{E,w}(ϖ_w)`, and the abelian character of (5.31) an Artin
  character); printed p. 142 (`P(Frob_w, W^{n−1}) = P(τ_p, E_w)^a` and the system
  `W^{n−1} ⊗ α_E`, the coefficient field enlarged by the values of `α_E`); §5.3, printed
  pp. 142–144, with
  (5.32)–(5.33) on p. 143, in particular p. 143 (for `P` odd the character `χ` is not an
  Artin character) and p. 144 (the weight of the coefficient system is then one).
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
  Bordeaux 13 (2001), 167–187: §5.5, printed pp. 178–179, the form with multiplicity
  `L(Σ_v, s) = L(Π_v, s + (n − 1)/2)^a` that the endpoint, after the twist by a power of
  the cyclotomic character, expresses.
