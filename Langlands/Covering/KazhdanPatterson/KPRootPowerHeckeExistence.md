# The root characters of Kazhdan and Patterson are Hecke characters

The module `Langlands.Covering.KazhdanPatterson.KPRootPowerHeckeExistence` proves that the root
characters `ω_α^n` of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.1, p. 110) are Hecke characters. In the Library these characters are described by the
predicate `IsKPRootPowerHeckeCharacter D c ω i j χ` of
`Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement`:

`χ(x) = ω(m^n [m, m']^{n(n-1)/2})`, `[m, m'] = m m' m⁻¹ m'⁻¹`,

for every idele `x`, every lift `m` of the coroot matrix `α^∨(x)` (with `x` in position `i` and
`x⁻¹` in position `j`), and every lift `m'` of the diagonal matrix `e_i(-1)` with `-1` in position
`i`. The module shows that such a Hecke character `χ` exists when `ω` satisfies
`IsKPEisensteinCharacter D c σ ε ω` for a lift `σ` of the rational points. That predicate makes `ω`
continuous and trivial on the lifts `σ(t)` of rational diagonal matrices in
`kpPowerCenterPreimage D c`, which is Kazhdan and Patterson's assumption on the inducing character
(§II.1, p. 107). Without this triviality the conclusion fails. Take `n = 1`, the trivial
extension of `GL_2` over `ℚ`, and the continuous quasicharacter `diag(t₁, t₂) ↦ |(t₁)₂|₂`, where
`(t₁)₂` is the `2`-adic component. Its root character is `x ↦ |x₂|₂`, which takes the value `1/2`
at the principal idele `2`, so it is not a Hecke character. This is the first assertion of
`KPEisensteinHolomorphyProperties`, which Kazhdan and Patterson state without proof when they
introduce `ω_α^n = ω ∘ H_α`.

## Main results

- `exists_isKPRootPowerHeckeCharacter_of_commutator`. Let `D` be restricted-product cocycle data
  for `GL_r(𝔸_K)` whose coefficients are killed by `n`, with the topological hypotheses `hOpen`,
  `hπ` of the adelic cover. Let `σ` be a lift of `GL_r(K)` over `AdelicGL.rational`, and let `ω`
  satisfy `IsKPEisensteinCharacter D c σ ε ω`. Let `i, j` be indices such that, for all ideles
  `x, y` and all lifts `m₁` of `α^∨(x)` and `m₂` of `α^∨(y)`, `[m₁, m₂]^{n(n-1)/2} = 1`. Then
  there is a Hecke character `χ` with `IsKPRootPowerHeckeCharacter D c ω i j χ`.
- `kpWeil_exists_isKPRootPowerHeckeCharacter`. For the cover
  `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, which is built from the
  Hilbert symbol of Kazhdan and Patterson and satisfies the coefficient condition `hcoeff` of
  `KPEisensteinHolomorphyStatement`, the commutator condition holds whenever `i ≠ j`. So for every
  rational lift `σ`, every `ε`, every `ω` with `IsKPEisensteinCharacter` and every `i ≠ j`, the
  root character is a Hecke character. With `σ` the rational lift
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, this gives the first conjunct of
  `KPEisensteinHolomorphyProperties` in `KPEisensteinHolomorphyStatement`.

## Supporting definitions and lemmas

- Groups of class two (section `ClassTwo`). If `[a, b]` is central, then
  `[a ^ k, b] = [a, b] ^ k` (`commutatorElement_pow_left_of_mem_center`), and
  `(a b)^k [a, b]^{k(k-1)/2} = a^k b^k` (`mul_pow_mul_commutatorElement_pow_choose`, stated with
  `k.choose 2`). If `[b, c]` is central, then `[a b, c] = [a, c][b, c]`
  (`commutatorElement_mul_left_of_mem_center`). Central factors do not change commutators
  (`commutatorElement_mul_left_central`, `commutatorElement_mul_right_central`).
- Coroots (section `Coroot`). `kpCorootTuple i j` is the homomorphism
  `x ↦ (x in position i) · (x⁻¹ in position j)` of commutative groups. It commutes with every group
  homomorphism (`kpCorootTuple_map`). `kpCorootMatrix i j : Ideles K →* AdelicGL K r` is the
  coroot matrix `α^∨`, and it is continuous (`continuous_kpCorootMatrix`). `kpSignMatrix K i` is
  `e_i(-1)`. Invertible diagonal matrices commute (`diagonalMatrixUnits_commutatorElement`), and
  `AdelicGL.rational` sends the rational diagonal matrix of `d` to the adelic diagonal matrix of the
  principal ideles of `d` (`rational_diagonalMatrixUnits`).
- Lifts in the adelic cover (section `Cover`). The kernel of `kpNumberFieldAdelicProjection D` is
  central (`kpNumberFieldAdelicProjection_ker_le_center`, the subgroup form of
  `kpNumberFieldAdelicProjection_ker_commute` from `KPMetaplecticForms`), so commutators of lifts depend only on
  the projections (`kpNumberFieldAdelic_commutatorElement_eq`). Its elements are killed by `n`, so
  `m ^ n` depends only on the projection (`pow_eq_of_map_eq_of_central_kernel` from
  `Langlands.GroupTheory.NilpotentPowerSection`). Hence `kpRootPowerLift D u g`, which is
  `m ^ n [m, m']^{n(n-1)/2}` for chosen lifts `m` of `g` and `m'` of `u`, equals this expression
  for all lifts (`kpRootPowerLift_eq`). It lies over `g^n [g, u]^{n(n-1)/2}`
  (`kpNumberFieldAdelicProjection_kpRootPowerLift`). For `g = α^∨(x)` and `u = e_i(-1)` it lies
  over `α^∨(x)^n`, which is in `kpPowerCenterImage` (`kpRootPowerLift_mem`). This gives the element
  `kpRootPowerElement D c hA i j x` of `kpPowerCenterPreimage D c`.

## Proof of `exists_isKPRootPowerHeckeCharacter_of_commutator`

The proof constructs `χ` as the descent of an idele character `χ₀ = ω ∘ ρ` through the principal
ideles (`HeckeCharacter.ofIdeleCharacter`). Here `ρ(x) = kpRootPowerElement D c hA i j x`.

1. *`ρ` is a homomorphism* (`kpRootPowerLift_mul`). Take lifts `m₁`, `m₂`, `m'` of `α^∨(x)`,
   `α^∨(y)`, `e_i(-1)`. The commutators `[m₁, m₂]`, `[m₁, m']`, `[m₂, m']` lie over commutators of
   diagonal matrices, which are trivial, so they are central. The class-two power formula gives
   `(m₁ m₂)^n = m₁^n m₂^n [m₁, m₂]^{-n(n-1)/2}`, and the last factor is `1` by the commutator
   hypothesis. Bimultiplicativity gives
   `[m₁ m₂, m']^{n(n-1)/2} = [m₁, m']^{n(n-1)/2} [m₂, m']^{n(n-1)/2}`. Since `m₁ m₂` lifts
   `α^∨(xy)`, the element for `xy` is the product of the elements for `x` and `y`.
2. *Continuity.* Since `kpNumberFieldAdelicProjection D` is a surjective local homeomorphism, it
   is an open quotient map. Composed with it, `kpRootPowerLift D (p m')` is the continuous map
   `m ↦ m^n (m m' m⁻¹ m'⁻¹)^{n(n-1)/2}` (`continuous_kpRootPowerLift`). Composing with the
   continuous coroot matrix and with `ω` (continuous by `IsKPEisensteinCharacter`) shows that
   `χ₀` is continuous.
3. *Triviality on principal ideles.* For `a ∈ K^×`, the elements `σ(α^∨(a))` and `σ(e_i(-1))`
   lift `α^∨(a)` and `e_i(-1)`, by the property of `σ` and `rational_diagonalMatrixUnits`. Hence
   `ρ(a) = σ(α^∨(a))^n [σ(α^∨(a)), σ(e_i(-1))]^{n(n-1)/2} = σ(α^∨(a)^n)`, because rational
   diagonal matrices commute. The third condition of `IsKPEisensteinCharacter` makes `ω` trivial on
   `σ` of rational diagonal matrices.
4. *The predicate.* For lifts `m`, `m'` of `α^∨(x)`, `e_i(-1)`, `kpRootPowerLift_eq` identifies
   `ρ(x)` with `m^n [m, m']^{n(n-1)/2}`, and `χ(x) = χ₀(x)` holds by definition of the descent.

## Proof of the commutator condition for the Hilbert-symbol cover

`torusCommutatorPairing_kpCorootTuple` computes the torus commutator pairing of
`Langlands.Covering.KazhdanPatterson.TorusCover` on two coroot tuples of the same root, for a
skew-symmetric bimultiplicative `H` and `i ≠ j`:
`torusCommutatorPairing H c (α^∨(a)) (α^∨(b)) = (H(a, b)^2)⁻¹`. It uses
`torusCommutatorPairing_flip`, `torusCommutatorPairing_mulSingle` and the facts that the
determinant of `α^∨(b)` is `1` and that its entries in positions `i` and `j` are `b` and `b⁻¹`.

`kpWeil_commutatorElement_coroot_pow_eq_one` then proves `[m₁, m₂]^{n(n-1)/2} = 1` for lifts
`m₁`, `m₂` of `α^∨(x)`, `α^∨(y)` on the cover built from the Hilbert symbol. Write `N = n(n-1)/2`.
Since `[m₁, m₂]` is central, `[m₁, m₂]^N = [m₁^N, m₂]`, so it suffices that `m₁^N` and `m₂`
commute. They lie over the diagonal matrices of the idele tuples `α^∨(x'^N)` and `α^∨(y')`, where
`x', y'` correspond to `x, y` under `IdeleGroup.equivAdeleRingUnits`. By
`kpIdelicDiagonal_commute_iff`, used with the place pairing
`WeilHilbertSymbol.kpNumberFieldPlacePairing` and `H = (ideleHilbertPairing hζ)⁻¹`, they commute
exactly when `torusCommutatorPairing H c (α^∨(x'^N)) (α^∨(y'))` is trivial. This value is
`(H(x', y')^{2N})⁻¹`. Here `2N = n(n-1)` because `n(n-1)` is even, and `H` takes values in
`rootsOfUnity n K`, so the value is `1`.

The hypothesis `hD` of `kpIdelicDiagonal_commute_iff` says that the local cocycles of the data
are the pulled-back Steinberg cocycles. It holds by definition of
`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`. Its hypothesis `hcoeff` is the coefficient
condition of the same name in `KPEisensteinHolomorphyStatement`.
