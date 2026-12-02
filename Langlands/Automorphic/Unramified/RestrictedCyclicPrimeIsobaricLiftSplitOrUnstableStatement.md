# Cyclic base change of a cusp supercuspidal at a conjugate pair, outside the non-split twist-stable case

`Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement`
is a proposition definition. It has the hypotheses and the conclusion of
`RestrictedCyclicPrimeIsobaricLiftStatement`, the restricted form of Arthur–Clozel,
Theorem III.4.2(a). It adds one hypothesis: the class is not in the non-split
twist-stable case at the conjugate pair (`¬ IsNonsplitTwistStablePair`, module
`Langlands.Automorphic.Unramified.NonsplitTwistStablePair`).
`RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement` covers the
complementary case. The module states the proposition and does not prove it.

Its universe parameters, in order, are `uF, uE, uV, uW`, as in
`RestrictedCyclicPrimeIsobaricLiftStatement`. `F` lives in `uF` and `E` in `uE`.
`uV` and `uW` are the universes of the spectral presentations over `F` and over
`E`.

## The statement

The binders are those of `RestrictedCyclicPrimeIsobaricLiftStatement`, in the
same order. Only hypothesis 5 below is new.

**Fields.** `F` and `E` are CM number fields (`NumberField.IsCMField`), and `E`
is an `F`-algebra. `E/F` is Galois and `Module.finrank F E` is prime, so `E/F`
is cyclic of prime degree `ℓ`. The additive adele quotients of `F` and `E` are
compact; the vocabulary of cuspidal classes requires these instance hypotheses.

**The character.** `η` is a Hecke character of `F` with `η.HasNormKernel E`: it
takes the value `1` exactly on the image of the idele-class norm from `E`.

**The place.** `v` is a finite place of `F` with `v ≠ Harris.conjPlace F v`. Write
`c(v)` for `Harris.conjPlace F v`, the complex conjugate place.

**The class.** `S` is a cuspidal realization over `F` of index `r` (matrix rank
`n = r + 1`). The hypotheses are:

1. `S` has unitary central character
   (`ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S`);
2. `S.isoClass` has a supercuspidal component at `v`
   (`IsoClass.HasSupercuspidalComponent`);
3. `S.isoClass` has a supercuspidal component at `c(v)`;
4. `S.isoClass` is not isomorphic to its twist by `η ∘ det`:
   `¬ IsoClass.IsFiniteOrderDeterminantTwist η S.isoClass S.isoClass`;
5. `¬ S.IsNonsplitTwistStablePair E η v`. By `not_isNonsplitTwistStablePair_iff`
   this says: `v` has two distinct places of `E` above it, or no presentation of
   `S` has at `v` a supercuspidal component isomorphic to its twist by
   `η_v ∘ det`, or one of the same two holds at `c(v)`. With hypotheses 2 and 3,
   and `ℓ` prime, it reads: `v` splits in `E`, or `S_v ≇ S_v ⊗ η_v`, or the same
   holds at `c(v)`. The page of the module `NonsplitTwistStablePair` explains
   this reading;
6. there are a number field `D` over `F` (in the universe of `F`) and a unitary
   Hecke character `ξ` of `D` such that `S.isoClass` is a weak automorphic
   induction of `ξ` (`S.isoClass.IsWeakAutomorphicInductionOf ξ`).

**Conclusion.** There is a cuspidal class `d` over `E` of index `r` with two
properties. The isobaric datum `ofCuspidal d` is unitary. It is a weak base
change of `ofCuspidal S.isoClass` (`IsobaricData.IsWeakBaseChangeOf`).

## The two cases

`RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement` has the same
hypotheses, except that hypothesis 5 is replaced by `S.IsNonsplitTwistStablePair E η v`.
Its conclusion is the same. The two hypotheses are a proposition and its
negation. So the two statements together imply
`RestrictedCyclicPrimeIsobaricLiftStatement` at the same universe levels, by case
distinction on `S.IsNonsplitTwistStablePair E η v`. This module does not contain
that implication.

For a fixed realization `S`, the condition
`¬ S.HasTwistStableSupercuspidalComponent η v` supplies hypothesis 5 by
negating the conjunct about the local twist at `v`. At `c(v)` one still uses
the supercuspidality hypothesis 3.

## How the statement can be proved

Arthur and Clozel prove Theorem III.4.2(a) by comparing the discrete parts of
the twisted trace formula of `GL_n` over `E` and the trace formula of `GL_n` over
`F` (identity (4.1) = (4.2), printed pp. 203–204). Under hypothesis 5 the simple
forms of the two trace formulas suffice: cusp forms at one place of the pair
`v`, `c(v)`, and functions supported on regular elliptic elements at the other.
The argument below is not formalized in this module. For each step it names the
Library results that carry it, and the local statements that the Library states
without proof.

**Notation.** `n = r + 1`, `ℓ = [E : F]`, and `σ` generates `Gal(E/F)`. For a
place `x` of `F` put `E_x = E ⊗_F F_x`. Since `ℓ` is prime, there are two cases.
Either `x` splits, `E_x ≅ F_x^ℓ`, and `σ` permutes the factors cyclically
(Arthur–Clozel, printed p. 4). Or `x` has a single place `w` above it, `E_x = E_w`
is cyclic of degree `ℓ` over `F_x`, and `η_x` has order `ℓ` with kernel the norm
group `N_x = N(E_w^×)`. If `x` splits, put `N_x = F_x^×`. A function `φ_x` on
`GL_n(E_x)` and a function `f_x` on `GL_n(F_x)` are *concordant* (`AreConcordant`,
module `Langlands.BaseChange.OrbitalIntegral`; Henniart–Lemaire I.2.5) when two
things hold. The orbital integrals of `f_x` vanish at the regular semisimple
elements that are not norms. At associated pairs, the `σ`-orbital integrals of
`φ_x` equal the orbital integrals of `f_x`. At a finite place `x`, the
character of an admissible representation of finite length is locally
integrable and locally constant on the regular semisimple set
(Henniart–Lemaire II.2.8, printed p. 68, with `σ = 1`). By the Weyl integration
formula the trace `tr π(f_x)` at such a place is determined by the regular
semisimple orbital integrals of `f_x`.

0. **Normalization.** A twist by `|det|^{it}` makes the central character of `S`
   trivial on the positive reals `A⁺` embedded at the infinite places. This is
   the normalization of the trace formulas below, on `L²(A⁺ G(F) \ G(𝔸_F))`.
   A weak base change of the twisted class is the twist by `|det|_E^{it}` of a
   weak base change of `S`, since `|x|_E = |N_{E/F} x|_F`. So it suffices to treat
   the twisted class. By hypothesis 1, `S` and all its local components are
   unitary.

1. **The place carrying cusp forms.** By hypothesis 5 there is a place `u` among
   `v`, `c(v)` such that `u` splits in `E` or `S_u ≇ S_u ⊗ η_u`. Let `u'` be the
   other place of the pair; `u' ≠ u` because `v ≠ c(v)`. At `u` one needs
   concordant `φ_u` and `f_u`, both with vanishing constant terms, with
   `tr S_u(f_u) ≠ 0`. Hypothesis 5 supplies them in two ways.
   - *`u` splits.* Take for `f_u` a pseudo-coefficient of `S_u`
     (`exists_cuspForm_pseudoCoefficient`, module
     `Langlands.BaseChange.SupercuspidalCutoffPseudoCoefficient`). It has
     vanishing constant terms and `tr S_u(f_u) = 1`. A forward matrix
     coefficient need not do: in rank one, for a character of order three of
     the units, its trace is the integral of the square of the character, which
     is zero. Take `φ_u = f_u ⊗ e ⊗ ⋯ ⊗ e`, where `e` is the normalized
     idempotent of a compact open subgroup under which `f_u` is bi-invariant.
     It is concordant with `f_u`, because the ordered convolution of its factors
     is `f_u`. This is the first branch of `SplitSupercuspidalAuxiliaryTestsStatement`,
     proved as `splitSupercuspidalAuxiliaryTests`. The vanishing needed of `φ_u`
     is along the localizations at `u` of the rational parabolic subgroups of
     `Res_{E/F} GL_n`. Such a subgroup is `Res_{E/F} P` for a proper parabolic
     subgroup `P` of `GL_n` over `E`. Its group of points at `u` is the product
     of the proper parabolic subgroups `P(E_w)` of the factors `GL_n(E_w)`,
     `w | u`. The constant term of `φ_u` along it is the tensor product of the
     constant terms of the factors. It vanishes because the first factor is the
     cusp form `f_u`. Along a parabolic subgroup that is proper in only some
     factors, such as `GL_n × P`, the constant term of `φ_u` need not vanish.
     Such subgroups are not localizations of rational parabolic subgroups.
   - *`u` does not split, and `S_u ≇ S_u ⊗ η_u`.* Let `Π_u` be a `σ`-lift of `S_u`
     to `GL_n(E_u)` (`IsSigmaLift`, Henniart–Lemaire II.2.7, printed p. 67). It
     comes with an isomorphism `A` of `Π_u` onto its `σ`-conjugate and a constant
     `c_u ≠ 0` such that `tr(Π_u(φ) ∘ A) = c_u · tr S_u(f)` for all concordant
     pairs. It exists by `DiscreteSeriesSigmaLiftStatement` (Arthur–Clozel,
     Theorem I.6.2(a), printed p. 51, proved in §I.6.3 by the simple trace
     formulas; Henniart–Lemaire II.4.6(1)). The characters of `F_u^×` trivial on
     `N_u` are the powers of `η_u`, a group of prime order `ℓ`. Since
     `S_u ≇ S_u ⊗ η_u`, the stabilizer of `S_u` in this group is trivial.
     `CuspidalSigmaLiftStructureStatement` (Henniart–Lemaire II.4.12, printed
     p. 96) then says that `Π_u` is irreducible and supercuspidal; it is
     `σ`-stable by `A`. The Library proves `CuspidalSigmaLiftStructureStatement`
     from four local statements (`cuspidalSigmaLiftStructure_from_selfPair`,
     module `Langlands.BaseChange.CuspidalSigmaLiftStructureFromSelfPair`). It
     proves two of them: `SigmaLiftUniquenessStatement` and
     `SigmaDiscreteSeriesOrbitDecompositionStatement`. It states the other two
     without proof: `DiscreteSeriesSigmaLiftStatement`, and
     `SigmaLiftSelfPairLFactorStatement`, the local Rankin–Selberg identity for a
     lift and its contragredient (Henniart–Lemaire II.4.6(4) with II.2.9(5)).
     `TwistedSupercuspidalCuspFormMatchingStatement` gives concordant cusp forms
     `φ_u`, `f_u` with `tr(Π_u(φ_u) ∘ A) ≠ 0`. The Library derives it from the
     local descent statement `SigmaStableSupercuspidalDescentStatement` and the
     proved `supercuspidalCoefficientEllipticMatching`
     (`twistedSupercuspidalCuspFormMatchingFromDescentAndEllipticMatching`). By
     the lift identity, `tr S_u(f_u) = c_u⁻¹ · tr(Π_u(φ_u) ∘ A) ≠ 0`.

   In this branch the only global result of Arthur–Clozel, Chapter III, that
   enters is Theorem III.3.1. The proof of Theorem I.6.2(a) uses it (printed
   p. 55), and the Library proves it (`cyclicCuspidalFiber`). Proposition I.6.6,
   which would give the shape of `Π_u` directly, is not used: its proof uses
   Lemma III.6.6 (printed p. 58).

2. **The place with elliptic support.** At `u'` only hypothesis 2 or 3 is used:
   `S_{u'}` is supercuspidal. It may be isomorphic to its twist by `η_{u'}`, and
   `u'` may or may not split. One needs concordant `f_{u'}` and `φ_{u'}`, with
   `f_{u'}` supported on regular elliptic elements, `φ_{u'}` supported on
   `σ`-elliptic elements, and `tr S_{u'}(f_{u'}) ≠ 0`.
   - *The character of `S_{u'}` is not zero at every regular elliptic norm.*
     Write `π = S_{u'}`, with central character `ω`, `N = N_{u'}` and
     `m = [F_{u'}^× : N]`, which is `1` or `ℓ`. By Lemma I.1.4 of Arthur–Clozel
     (printed p. 8), a regular elliptic `γ` is a norm exactly when
     `det γ ∈ N`; if `u'` splits, every element is a norm. Let `f` be the
     pseudo-coefficient of `π` used in step 1. It satisfies `tr π(f) = 1` and
     `tr ρ(f) = 0` for every irreducible admissible `ρ ≇ π` with central
     character `ω`. Put
     `g(x) = m⁻¹ Σ_z ω(z) f(z x) · 1_N(det x)`,
     the sum over representatives `z` of `F_{u'}^×/N`, viewed as scalar
     matrices. Central translation and multiplication by a function of the
     determinant preserve vanishing constant terms, so `g` is a cusp form.
     Expand `1_N ∘ det = m⁻¹ Σ_κ κ ∘ det` over the characters `κ` of
     `F_{u'}^×/N`. Since `tr ρ(f(z ·)) = ω_ρ(z)⁻¹ tr ρ(f)`, this gives
     `tr π(g) = m⁻² Σ_κ (Σ_z κ(z)^{-n}) tr(π ⊗ κ)(f)`. The inner sum is `m` if
     `κ^n = 1` and `0` otherwise. If `κ^n = 1`, then `π ⊗ κ` has central
     character `ω`, so `tr(π ⊗ κ)(f)` is `1` if `π ⊗ κ ≅ π` and `0` otherwise.
     Hence `tr π(g) = m⁻¹ · #{κ : π ⊗ κ ≅ π} > 0`.
     The orbital integrals of a cusp form vanish at the regular semisimple
     elements that are not elliptic, by descent to the constant term
     (Henniart–Lemaire II.4.5, formula (1), printed p. 86, with `σ = 1`). Also,
     `g` vanishes where `det ∉ N`. By the Weyl integration formula, `tr π(g)` is
     therefore an integral of the character `Θ_π` over regular elliptic
     elements with determinant in `N`. So `Θ_π(γ₀) ≠ 0` for some regular
     elliptic `γ₀` with `det γ₀ ∈ N`, and `γ₀` is a norm.
   - *The tests.* The regular elliptic elements with determinant in `N` form an
     open set, invariant under conjugation, and `Θ_π` is locally constant on it.
     Let `V` be a compact open neighbourhood of `γ₀` in that set on which `Θ_π`
     is constant, and `f_{u'} = vol(V)⁻¹ 1_V`. Then `tr S_{u'}(f_{u'}) = Θ_π(γ₀) ≠ 0`
     and `f_{u'}` is supported on regular elliptic elements. Its orbital
     integrals vanish off the norms, since every conjugate of a point of `V` is
     a norm. The second half of `EllipticTransferStatement`, proved as
     `ellipticTransfer` (Henniart–Lemaire I.2.5, restricted to the elliptic
     sets), gives `φ_{u'}` concordant with `f_{u'}` and supported in the
     `σ`-elliptic set. When `u'` splits, the second branch of
     `splitSupercuspidalAuxiliaryTests`, with the proved
     `twistedSupercuspidalEllipticNonvanishing`, also gives such a pair.

3. **The other places.** Let `B` be a finite set of finite places of `F`,
   containing `u` and `u'`, outside which `S`, `E/F` and `η` are unramified.
   - *Infinite places.* `F` is totally complex, so every infinite place `x`
     splits in `E` and `E_x ≅ ℂ^ℓ`. Choose a smooth compactly supported `h` on
     `GL_n(ℂ)` with `S_x(h) ≠ 0`, and put `k = h^* * h`. Since `S_x` is unitary,
     `S_x(k) = S_x(h)^* S_x(h)` is a nonzero positive trace-class operator. The
     tensor `φ_x = k ⊗ ⋯ ⊗ k` matches the convolution `f_x = k * ⋯ * k`
     (Arthur–Clozel (5.1)–(5.2), printed pp. 48–49; stated in the Library as
     `SplitArchimedeanMatchingStatement`), and `tr S_x(f_x) = tr(S_x(k)^ℓ) > 0`.
   - *Finite places of `B` other than `u` and `u'`.* Put
     `K_m = 1 + ϖ^m M_n(𝒪_x)`. For `m` large, `S_x` has nonzero `K_m`-fixed
     vectors. Moreover every element of `K_m` is an `ℓ`-th power `y^ℓ` with `y`
     in `GL_n(F_x)`, by the binomial series in characteristic zero. As `y` is
     fixed by `σ`, `y^ℓ` is the norm of `y`. If the character `Θ_{S_x}` vanished
     at the regular semisimple elements of `K_m`, then
     `dim S_x^{K_m} = vol(K_m)⁻¹ ∫_{K_m} Θ_{S_x}` would be zero, because the
     singular set has measure zero. So `Θ_{S_x}(γ₁) ≠ 0` for some regular
     semisimple `γ₁ ∈ K_m`. Let `V ⊆ K_m` be a compact open neighbourhood of `γ₁`
     of regular semisimple elements on which `Θ_{S_x}` is constant, and
     `f_x = vol(V)⁻¹ 1_V`. Then `tr S_x(f_x) = Θ_{S_x}(γ₁) ≠ 0`, `f_x` has
     regular support, and its orbital integrals vanish off the norms. The proved
     `regularTransfer` (Henniart–Lemaire I.2.5) gives a concordant `φ_x`.
   - *Finite places outside `B`.* Take for `φ_x` and `f_x` the units of the
     spherical Hecke algebras, so `tr S_x(f_x) = 1`. If `E_x` is an
     unramified field extension, the normalized units are concordant by
     `fundamentalLemma` in `Langlands.BaseChange.FundamentalLemma`
     (Arthur–Clozel, Theorem I.4.5). If `E_x` splits, `φ_x` is the tensor
     of the units on the factors in cyclic order. Its ordered convolution is
     the unit `f_x` by idempotence, giving concordance by `splitMatching`
     (Arthur–Clozel, §I.5, printed pp. 48–50).

   Put `φ = ⊗_x φ_x` and `f = ⊗_x f_x`. Then `tr S(f) = ∏_x tr S_x(f_x) ≠ 0`.

4. **The global identity.** `GeneralLinearBaseChangeBasePlaceTraceComparisonStatement`,
   proved as `generalLinearBaseChangeBasePlaceTraceComparison` (module
   `Langlands.TraceFormula.GeneralLinearBaseChangeBasePlaceTraceComparisonProof`),
   applies with base place `u'`. Its hypotheses hold as follows.
   - `φ` is `σ_{u'}`-elliptic at `u'` and `f` is regular elliptic at `u'`
     (step 2).
   - `φ = φ₁ * φ₂` and `f = f₁ * f₂`. At every finite place, put a
     normalized idempotent of a compact open subgroup in the first factor and
     the given local test in the second. Choose the subgroup so that the test
     is bi-invariant, giving `φ_x = e_{\phi,x} * φ_x` and
     `f_x = e_{f,x} * f_x`. The second factors at `u` are thus the cusp
     forms from step 1. Their radical integrals vanish along the localizations
     of all proper rational parabolic subgroups, so the adelic constant terms
     of `φ₂` and `f₂` vanish along those subgroups. The functions of step 3
     at the infinite places already factor as convolutions of smooth
     compactly supported functions. Smooth compactly supported functions
     act on the cuspidal spectrum by Hilbert–Schmidt operators, which gives
     the Hilbert–Schmidt conditions.
   - The orbital integrals of `f` vanish at the rational points that are not
     norms, and match those of `φ` at the norms, up to a positive constant `c`
     fixed by the measures. This follows from the concordance at every place,
     because a rational point is a global norm exactly when it is a local norm
     everywhere (Arthur–Clozel, Lemma I.1.2, as used on printed p. 44).

   The conclusion is `tr(R(φ) ∘ I_θ) = c · tr R(f)`. Since `φ₂` and `f₂` have
   vanishing constant terms, both operators have image in the cuspidal
   spectrum. By multiplicity one, the left side is `Σ_Π tr(Π(φ) ∘ I_Π)` over the
   cuspidal representations `Π` of `GL_n(𝔸_E)` isomorphic to their
   `σ`-conjugates, with `I_Π` induced by `I_θ`. The other cuspidal
   representations are permuted by `I_θ` without fixed points and contribute
   nothing. The right side is `Σ_π tr π(f)` over the cuspidal representations
   `π` of `GL_n(𝔸_F)`. Both series converge absolutely, since each operator is
   a product of two Hilbert–Schmidt operators. The Library's comparison for
   descent organizes the same expansions
   (`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfSplitTestChoice`).

5. **Separation and conclusion.** Vary the components at finitely many places
   `p ∉ B`. At the places `q | p` of `E`, replace the units by spherical
   functions `h_{p,q}`. At `p`, replace the unit by the product of their images
   under the base change homomorphisms `b_{p,q}`. At a place with one `q`,
   `fundamentalLemma` gives concordance. At a split place each `b_{p,q}`
   is the identity in split coordinates, and their product is the convolution
   of the `h_{p,q}` in cyclic order. Here `splitMatching` gives concordance.
   Thus step 4 applies to every such variation. The characters of the
   spherical Hecke algebras that occur, those of the `Π`
   above `q` and those of the `π` at `p`, come from unitary representations. So
   they are bounded by the `L¹` norm and take conjugate values at the adjoint.
   `SphericalLowerFibreComparisonStatement`, proved as
   `sphericalLowerFibreComparison` (module
   `Langlands.TraceFormula.LowerCharacterFibreComparison`), applies at the
   index of `S` on the side of `F`. It gives

   `Σ_{Π : χ_Π = χ_S ∘ b} tr(Π(φ) ∘ I_Π) = c · Σ_{π : χ_π ∘ b = χ_S ∘ b} tr π(f)`,

   with both conditions imposed at all places outside `B`. (Arthur and Clozel
   instead restrict to finitely many representations by fixing the level and
   the infinitesimal character, printed pp. 44–45.) A cuspidal `π` in the
   fibre on the right has, at almost all places, the same residue-degree
   powers of Satake parameters as `S`. By Theorem III.3.1 (printed p. 201; in
   the Library, `cyclicCuspidalFiber`) it is then `S ⊗ (χ ∘ det)` for a Hecke
   character `χ` trivial on the norms, that is, a power of `η`. Each such twist
   has the trace of `S` at `f`. At each finite place `x`, `f_x · (η_x^j ∘ det)` and
   `f_x` have the same regular semisimple orbital integrals, because those of
   `f_x` vanish off the norms and the determinant of a norm is a norm. At each
   complex place `η_x` is trivial. The right side is therefore
   `c · t · tr S(f) ≠ 0`, where `t ≥ 1` is the number of distinct
   twists. Hence the left side is not zero, and some `σ`-stable cuspidal `Π`
   has the character `χ_S ∘ b_{p,q}` at every place `q | p` outside `B`. Its
   Satake parameters at `q` are the residue-degree powers of those of `S` at
   `p`, so `Π` is a weak base change of `S`. Its central character is trivial
   on `A⁺`, and `Π` occurs in `L²`, so this central character is unitary.
   After the inverse twist of step 0, the class `d` of `Π` satisfies the
   conclusion.

So hypothesis 5 is used in step 1 only, to obtain concordant cusp forms that see
`S`. Hypotheses 2 and 3 are used in steps 1 and 2. Hypothesis 1 is used in steps
0, 3 and 5. That `F` is totally complex is used at the infinite places in step 3.
Hypotheses 4 and 6 are not used. Of the Library's named statements, the
argument uses four that the Library states without proof. Three are local and
enter only the non-split branch of step 1: `DiscreteSeriesSigmaLiftStatement`,
`SigmaLiftSelfPairLFactorStatement` and `SigmaStableSupercuspidalDescentStatement`.
The fourth, `SplitArchimedeanMatchingStatement`, is the matching at the infinite
places in step 3. The steps also use standard facts cited above from
Arthur–Clozel and Henniart–Lemaire: characters as functions, the Weyl
integration formula, and the norm criteria. This page does not claim that the
Library contains all of them. The page of
`RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement` explains why step 1
fails in the complementary case.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989),
registered as `arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`). Printed
page numbers are those of the book; the PDF page is the printed page plus 14.

- Theorem III.4.2(a), printed p. 202, and its proof, pp. 203–206, with the
  separation of eigensystems on p. 204;
- Theorem III.3.1, printed p. 201, for the fibre of the base change of
  eigensystems;
- the norm at split places, printed p. 4; Lemma I.1.2 and its use on printed
  p. 44 (global and local norms); Lemma I.1.4, printed p. 8 (regular elliptic
  norms);
- Theorem I.4.5 (the fundamental lemma) and the finiteness argument of printed
  pp. 44–45;
- the split matching by ordered convolution in §I.5, printed pp. 48–50;
- Theorem I.6.2, printed p. 51, proved in §I.6.3 (printed pp. 54–57), with
  Theorem III.3.1 used on printed p. 55; Proposition I.6.6, printed p. 58,
  whose proof uses Lemma III.6.6.

G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour
`GL_n` en caractéristique non nulle*, Mém. SMF 124 (2011), registered as
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`
(SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`;
PDF page = printed page + 8): I.2.5, printed pp. 17–18 (concordance and
transfer); II.2.7, printed p. 67 (σ-lifts); II.2.8, printed p. 68 (character
functions); II.4.5, formula (1), printed p. 86 (descent of orbital integrals
to constant terms); II.4.6, printed pp. 88–89; II.4.12, printed p. 96.

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field,
`n < p`*, Invent. Math. 134 (1998), registered as `harris-1998-local-langlands`:
Proposition 4.8, printed p. 201, and its proof, pp. 201–203. That proof invokes
Lemma III.6.4 of Arthur–Clozel for the base change along a prime cyclic step and
the argument of Harris's Lemma 1.6. In the Library, Theorem III.4.2(a) is the
second premise of the monomial-transfer reduction
`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerReductionStatement`,
and `RestrictedCyclicPrimeIsobaricLiftStatement` is its restriction to the classes
to which that reduction applies it.

The statement is derived. It is the existence clause of Theorem III.4.2(a), in
the Library's vocabulary of weak base change, for the classes that satisfy the
hypotheses above. Arthur and Clozel state no such restricted form.
