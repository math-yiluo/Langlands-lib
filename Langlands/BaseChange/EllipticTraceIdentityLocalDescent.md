# Supercuspidal descent from an elliptic twisted trace identity

`Langlands.BaseChange.isSupercuspidal_of_ellipticTwistedTraceIdentity` gives the local
identification step of cyclic base change by the simple trace formula. Let `K` be a
nonarchimedean local field of characteristic zero and `E` a cyclic extension field with the
module topology over `K`, generator `σ` and degree `l`. In positive rank, let `π` be an
irreducible admissible representation of `GL_n(K)` and `τ` an irreducible supercuspidal
representation of `GL_n(E)`. An identity `HasEllipticTraceIdentity σ l π hπ τ`, together with
`CuspidalSigmaLiftExistenceStatement`, implies that `π` is supercuspidal. The four universe
parameters for `K`, `E` and the carriers of `π` and `τ` are independent of the universe for
the carrier of the reference representation delivered by `CuspidalSigmaLiftExistenceStatement`.
[Elliptic trace identity](EllipticTraceIdentityTransport.md),
[Supercuspidal σ-lift converse](CuspidalSigmaLiftExistenceStatement.md).

## Proof

1. Extract the intertwiner `A` of `τ` and constant `c ≠ 0` from
   `HasEllipticTraceIdentity`. Apply `sigmaStableSupercuspidalDescentReduction` to
   `CuspidalSigmaLiftExistenceStatement.{u, v, uV₀, uW}`, the form of E2 used here.
   The reduction uses Henniart–Lemaire II.4.12, Remarque with orbit length `s = 1`, reindexes
   from rank `1 * n` to `n`, and applies Schur's lemma to rescale its intertwiner to `A`.
   Thus `τ` is a σ-lift of an irreducible supercuspidal `π₀ : Representation ℂ (GL_n(K)) V₀`
   with this same `A` and some constant `c₀ ≠ 0`.
   [σ-stable descent reduction](SigmaStableSupercuspidalDescentReduction.md).
2. Give both groups their Borel measurable structures and fix Haar measures `μK` and `μE`.
   Put `N = N_{E/K}(Eˣ)`, an open subgroup of finite index in `Kˣ` by
   `IsCyclicAlgebra.normRange_isOpen_finiteIndex` (local class field theory).
   For any `f` supported in the regular elliptic set with `det g ∈ N` whenever `f g ≠ 0`,
   `ellipticNormCriterion` identifies each such `g` as a cyclic norm. Then
   `vanishesOffNorms_of_isNorm_support` gives the vanishing of the orbital integrals of `f`
   at regular non-norms. Part 2 of `ellipticTransfer` supplies a concordant `φ` supported in
   the σ-elliptic set. The two identities for the twisted trace of `(τ, A)` on `φ` give
   `tr π(f) = (c₀ / c) · tr π₀(f)`.
   [Norm image and orbital integrals](EllipticTwistRigidity.md),
   [Elliptic norm criterion](EllipticNormCriterion.md), [Elliptic transfer](EllipticTransfer.md).
3. Apply `ellipticTraceRigidity` with `H = N` and the nonzero ratio `c₀ / c`. This gives an
   equivalence `π ≅ π₀ ⊗ (χ ∘ det)` with `χ` trivial on `N`. The kernel of `χ` is open because
   it contains `N`. The kernel of `χ ∘ det` is open by continuity of determinant, and contains
   the kernel of determinant. Now `GeneralLinear.isSupercuspidal_twist_iff` transports
   supercuspidality to the twist, and `GeneralLinear.isSupercuspidal_iff_of_equiv` transports
   it to `π`.
   [Elliptic trace rigidity](EllipticTraceRigidity.md),
   [Supercuspidality under twisting](../Representation/Classification/SupercuspidalTwist.md),
   [Supercuspidality under equivalence](../Representation/Classification/Supercuspidal.md).

## Sources

- J. Arthur and L. Clozel, *Simple algebras, base change, and the advanced theory of the trace
  formula*, Annals of Mathematics Studies 120 (1989), Chapter 1, §6.3, printed pp. 54–57, for
  local identification at the non-split place. Chapter 1, Lemmas 1.3(i) and 1.4 give the norm
  criterion. The retained source is `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.4.12, Remarque, printed p. 97, for the
  supercuspidal σ-lift converse, and II.6.13, printed pp. 129–130, for local identification
  in positive characteristic. I.2.5 gives regular transfer, used on the elliptic sets in
  II.6.10. The retained source is
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`, SHA-256
  `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
