# B6 from strong cyclic base change and certified local cyclic base change

The module proves two propositions in the namespace `Langlands.Automorphic.Unramified`.
[Certified reduction statements](CertifiedStrongBaseChangeSupportReductionStatement.md)

- `towerBaseChangeHeckeComponentCertifiedReduction` has type
  `TowerBaseChangeHeckeComponentCertifiedReductionStatement.{uF, uK, uV, uW}`.
- `towerBaseChangeHeckeComponentCertifiedReductionTC` has type
  `TowerBaseChangeHeckeComponentCertifiedReductionTCStatement.{uF, uK, uV, uW}`.

Both take `Langlands.BaseChange.CertifiedLocalCyclicBaseChangeStatement.{uK, uK}` and
`CyclicStrongBaseChangeSupportStatement.{uK, uK, uK, uK, uV, uW}` as hypotheses. The certified
local hypothesis uses completions and supercuspidal classes in the universe `uK` of the
tower's levels. The conclusions are `TowerBaseChangeHeckeComponentStatement.{uF, uK, uV, uW}`
and its totally complex version `TowerBaseChangeHeckeComponentTCStatement.{uF, uK, uV, uW}`.

## Proof

Let `T` be a prime cyclic tower for `K/F` and `D`, `D'` unitary chains of weak base
changes from singleton cuspidal classes to Hecke families `μ`, `μ'`. Let `v` be a finite
place of `F` and `w` the unique place of `K` above it. Suppose the two supplied
presentations at the bottom have the same local component class at `v`.

1. Let `p` be the residue characteristic of `w`. Each step of completions along the
   places below `w` is a cyclic prime step `T.localStep v w hw hp i`. Certified local
   cyclic base change gives `Ch i` satisfying (W1)–(W4) with σ-lift certification for every
   `σ ≠ 1`. [Local steps](TowerPlacesBelow.md)
2. `exists_common_hasLevelSupport_zero` gives a common supercuspidal support `s₀` of
   `D 0` and `D' 0` at the bottom using `IsobaricData.exists_common_hasLocalSupercuspidalSupport_ofCuspidal`.
   The proof of `exists_common_hasLevelSupport_last` passes `Ch i` and its σ-lift certification
   to clause N′ for both chains at each step. This carries the common support to a common
   support `s` at the top.
   [Common cuspidal support](../CuspidalCommonLocalSupport.md),
   [support transport](TowerSupportTransport.md)
3. By `eq_rankOneHeckeData_of_hasHeckeFamily`, the Euler-polynomial equalities in
   `EndsAtHeckeFamily` and recovery at the two presentation universes identify the terminal
   data with `rankOneHeckeData μ` and `rankOneHeckeData μ'`. The last data in the tower are
   their pullbacks along `T.topEquiv` by
   `PrimeCyclicBaseChangeTower.IsobaricChain.last_eq_arithmeticComap_terminal`, which
   applies `PositiveRankCuspidalClass.arithmeticComap_arithmeticComap_symm` to each
   constituent.
4. `sameFiniteComponentsAt_of_hasLocalSupercuspidalSupport` turns the common support into
   `HeckeFamily.SameFiniteComponentsAt` at the image of the last place below `w` under
   `finitePlaceEquiv T.topEquiv.symm`. This image is `w` by `placeBelow_last` and
   `arithmeticPlace_inverse`. This contradicts the assumed failure of a matching
   of the two families' local characters at `w`. [Hecke family comparison](HeckeFamilyLocalSupport.md)

The helper `towerBaseChangeHeckeComponent_of_certified_at` carries out these steps over
fixed fields `F` and `K`. The general theorem supplies the Euler-polynomial conjunct of
`cuspidalSpectralRigidity.{uK, uV}` and `cuspidalSpectralRigidity.{uK, uW}` to obtain
`CuspidalEulerConstituentRecoveryAt K` at the two presentation universes. The totally
complex theorem applies the general theorem with the same universe parameters.
[Cuspidal spectral rigidity](CuspidalSpectralRigidityProof.md)

## Inputs and sources

- `CyclicStrongBaseChangeSupportStatement` takes its strong transfer assertion from
  Arthur–Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula* (1989), Chapter III, Theorem 5.1 (printed pp. 212–213, PDF pp. 226–227). The
  local support assertion in clause N′ also uses Chapter I, §6, Lemmas 6.10 and 6.12
  (printed pp. 62 and 66). Source ID `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Strong base change on support](CyclicStrongBaseChangeSupportStatement.md)
- `BaseChange.CertifiedLocalCyclicBaseChangeStatement` supplies the certified local maps.
  Arthur–Clozel I.6.1–6.2 (printed p. 51, PDF p. 65) give local cyclic lifting.
  Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle* (2011), II.2.7 (printed p. 67, PDF p. 75), defines the σ-lift
  used in the certification. Source ID
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
  [Certified local base change statement](../../BaseChange/CertifiedLocalCyclicBaseChangeStatement.md)
- The Euler-polynomial conjunct of `cuspidalSpectralRigidity` supplies the recovery of
  cuspidal constituents with multiplicity. It is the numerical step of Jacquet–Shalika,
  *On Euler products and the classification of automorphic forms II* (1981), Theorem (4.4)
  (printed p. 809, PDF p. 34). Source ID `jacquet-shalika-1981-euler-ii`, SHA-256
  `4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`.
  [Cuspidal spectral rigidity](CuspidalSpectralRigidityProof.md)
- Zelevinsky, *Induced representations of reductive p-adic groups II* (1980), Proposition
  1.10 (printed p. 174, PDF p. 11), gives the existence of supercuspidal support in step 2
  and the uniqueness used at the rank-one endpoints in step 4. Source ID
  `zelevinsky-1980-induced-ii`, SHA-256
  `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
  [Common cuspidal support](../CuspidalCommonLocalSupport.md),
  [Hecke family comparison](HeckeFamilyLocalSupport.md)
