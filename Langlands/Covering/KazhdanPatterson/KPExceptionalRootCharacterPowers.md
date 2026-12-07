# The root characters at an exceptional point of the Kazhdan–Patterson cover

The module `Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers` proves that, on
the cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and Patterson
(`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), the root character of `(i, j)`, `i < j`, of an
exceptional quasicharacter `ω` is `‖·‖^{j-i}` (`kpWeil_onIdeles_eq_full_pow`). An exceptional
`ω` (`IsKPAdelicExceptionalCharacter`) has the idele norm as root character on the simple roots
only. The module derives the other roots: the root characters `ω^n_α = ω ∘ H_α` of Kazhdan and
Patterson (*Metaplectic forms*, §II.1, p. 110) are multiplicative in the root, because `H_α` is
`x ↦ s(α^∨(x^n))` and the cocycle is trivial on `n`-th powers. In the Library the root characters
are given by the section-free elements `m^n [m, m']^{n(n-1)/2}` of `IsKPRootPowerHeckeCharacter`,
and the multiplicativity is proved for these elements. The statement `KPExceptionalResidueStatement`
and its page use the value `‖·‖^{j-i}`.

## Torus pairings

The torus commutator pairing `torusCommutatorPairing H c` (module
`Langlands.Covering.KazhdanPatterson.TorusCover`) is computed for a skew-symmetric
bimultiplicative `H : U →* U →* B` with `torusCommutatorPairing_mulSingle`:
`torusCommutatorPairing H c t (e_b(a)) = H(det(t)^{2c+1} / t_b, a)`.

- `diagonalDeterminant_kpCorootTuple`: the coroot tuple `α^∨_{ij}(x)` has determinant `1`.
- `torusCommutatorPairing_kpCorootTuple_mulSingle_of_ne`: `α^∨_{kj}(x)` pairs trivially with a
  tuple supported at an index `i ∉ {k, j}`. The determinant is `1` and the entry at `i` is `1`.
- `torusCommutatorPairing_rootPower_aux`: for distinct `i`, `k`, `j`, the tuple
  `t = α^∨_{ik}(x^N) · e_k(u^N)⁻¹` pairs trivially with `α^∨_{kj}(x)` when
  `H(u, x) H(x, x) = 1`. Here `det t = u^{-N}`, `t_k = x^{-N} u^{-N}` and `t_j = 1`. So the pairing
  is `H(u^{-2cN} x^N, x) · H(u^{-N(2c+1)}, x^{-1}) = (H(u, x) H(x, x))^N = 1`.

## The cover

For any restricted-product cover `D` with coefficients killed by `n`:

- `IsKPRootPowerHeckeCharacter.onIdeles_eq`: a root character is `ω` composed with the root-power
  elements `kpRootPowerElement D c hA i j`.
- `IsKPAdelicExceptionalCharacter.rootPowerElement_simple`: at an exceptional `ω`, `ω` takes the
  root-power element of a simple root `(i, i + 1)` at `x` to `‖x‖`.

For the Hilbert-symbol cover, with the coefficient condition `hcoeff` of
`KPEisensteinHolomorphyStatement`:

- `idelePlaceComponent_equivAdeleRingUnits_symm_neg_one`: the idele `-1` has every place component
  equal to `-1`. The place components are the coordinates of the ring isomorphism
  `kpNumberFieldAdeleEquiv`.
- `ideleHilbertPairing_neg_one_mul_self`: the Steinberg relation `(-x, x) = 1` for the idelic
  Hilbert pairing. Every local factor is a Steinberg symbol, so `s(-a, a) = s(a, -a)⁻¹ = 1`
  (`SteinbergSymbol.swap`, `SteinbergSymbol.neg_self`).
- `kpWeil_kpRootPowerLift_mul_root`: for distinct `i`, `k`, `j`, the root-power element of
  `(i, j)` at `x` is the product of those of `(i, k)` and `(k, j)`. Take lifts `m₁`, `m₂` of
  `α^∨_{ik}(x)`, `α^∨_{kj}(x)`, and `a`, `b` of `e_i(-1)`, `e_k(-1)`. Then `m₁ m₂` lifts
  `α^∨_{ij}(x)`. Commutators of lifts of diagonal matrices are central, so the class-two identities
  of `KPRootPowerHeckeExistence` apply, with `N = n(n-1)/2`:
  `(m₁ m₂)^n = m₁^n m₂^n [m₁, m₂]^{-N}` and `[m₁ m₂, a] = [m₁, a][m₂, a]`. By
  `kpIdelicDiagonal_commute_iff` and the pairing computations above, `m₂` commutes with `a`, and
  `m₁^N (b^N)⁻¹` commutes with `m₂`. The second fact gives `[m₁^N, m₂] = [b^N, m₂]`, that is
  `[m₁, m₂]^N [m₂, b]^N = 1`. Together these give
  `(m₁ m₂)^n [m₁ m₂, a]^N = m₁^n [m₁, a]^N · m₂^n [m₂, b]^N`.
- `kpWeil_rootPowerElement_exceptional`: at an exceptional `ω`, `ω` takes the root-power element
  of `(i, j)`, `i < j`, at `x` to `‖x‖^{j-i}`, by induction on `j - i` with `k = j - 1`.
- `kpWeil_onIdeles_eq_full_pow`: the root character of `(i, j)`, `i < j`, of an exceptional `ω`
  is `‖·‖^{j-i}`.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. §II.1, printed p. 110
(PDF p. 77): the homomorphisms `H_α` and the root characters `ω^n_α = ω ∘ H_α`; printed p. 113
(PDF p. 80): exceptional `ω`.
