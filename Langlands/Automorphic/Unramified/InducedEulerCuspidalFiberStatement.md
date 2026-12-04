# Cuspidal classes with the same induced Euler polynomials are Galois conjugate (statement)

Module `Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement`, namespace
`Langlands.Automorphic.Unramified`. It contains one proposition definition and no proof:

- `Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement.{uF, uE, uW}`.

## Statement

Let `E/F` be a finite Galois extension of number fields (`F : Type uF`, `E : Type uE`,
`[Algebra F E] [IsGalois F E]`), with the hypothesis `CompactSpace (AdeleQuotient E)` that the
Library's cuspidal realizations over `E` carry. Let `T` and `T'` be cuspidal operator
realizations of `GL_{q+1}` over `E` (`CuspidalOperatorRealization E q`), and let `P` and `P'` be
spectral presentations of them (`CuspidalSpectralPresentation.{uE, uW}`), with spectral systems
`P.spectralSystem` and `P'.spectralSystem` on the finite places of `E`.

Suppose that for all but finitely many finite places `v` of `F`:

- both spectral systems are defined (outside their exceptional sets) at every finite place `w`
  of `E` above `v` (`FinitePlacesAbove E v`), and
- the induced Euler polynomials agree:
  `SpectralSystem.inducedEulerPolynomial P.spectralSystem v _ =
  SpectralSystem.inducedEulerPolynomial P'.spectralSystem v _`.

Here `inducedEulerPolynomial t v _` (module `Langlands.Representation.Unramified.WeakTransfer`)
is the product over the places `w` above `v` of the Euler polynomial of `t` at `w` with `X`
replaced by `X ^ f(w|v)`, where `f(w|v)` is the residue degree. At a place `v` unramified in
`E` it is the Euler polynomial of the unramified representation of `GL_{(q+1)[E:F]}(F_v)`
obtained by unramified automorphic induction from the components at the places above `v`;
this is the relation `SpectralSystem.IsArithmeticWeakInductionOf` uses.

Then there is `σ ∈ Gal(E/F)` (`σ : E ≃ₐ[F] E`) with
`T.isoClass.IsGaloisConjugate σ T'.isoClass`, that is
`T'.isoClass = IsoClass.galoisConj σ T.isoClass` (`isGaloisConjugate_iff`, module
`Langlands.Automorphic.OperatorArithmeticTransportClasses`).

No unitarity of the central characters is assumed, and the presentations may be any spectral
presentations of the two realizations.

## Source

Henniart–Herb 1995, §8.11, Lemma (printed p. 177) and its proof together with Lemma 8.13
(printed pp. 178–179). The lemma is stated for the cyclic extension `E/F` of §8: the cuspidal
representations `ρ` of `GL_m` over `E` such that `trace ρ_v(b_v φ_v) = trace τ_v(b_v φ_v)` for
all `v ∉ S` and all spherical `φ_v` (`b_v` the transfer homomorphism of unramified automorphic
induction, §7.8) are the conjugates of `τ` under `Gal(E/F)`. The proof of Lemma 8.13 identifies
`b_v` with induction of unramified Weil group parameters (with a reference to Henniart's
fundamental-lemma paper), so that condition says that the unramified components of `ρ` and of
`τ` above each `v ∉ S` have the same unramified automorphic induction, which is the equality of
induced Euler polynomials above. The proposition
here is that lemma for an arbitrary finite Galois extension.

## Remarks on the proof

Henniart–Herb prove the lemma when a cuspidal representation `π` of `GL_{md}` over `F` with
the induced unramified components exists, from the pole at `s = 1` of the partial
Rankin–Selberg `L`-function `L^S(π × π̃, s)` (Jacquet–Shalika) and the identity
`∏_{g ∈ Gal(E/F)} L^S(ρ × τ̃^g, s) = L^S(π × π̃, s)` of Lemma 8.13. The proposition here does
not assume `π`.

It also follows from Jacquet–Shalika's classification by Euler products: the restriction to
`E` of an induced unramified parameter is the sum of the Galois conjugates. So equal induced
Euler polynomials at `v` give, at each place `w` above `v`, the same Euler data for the full
Galois orbits `{T^g}` and `{T'^g}`. The recovery of cuspidal constituents from finite sums of
Euler data then identifies the two orbits. The Library proves the recovery statement as the
third conjunct of `cuspidalSpectralRigidity` (`CuspidalEulerConstituentRecoveryStatement`,
module `Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement`). The orbit
computation for weak induction is the content of `weakInductionOrbitBaseChange`
(`WeakInductionOrbitBaseChangeStatement`, module
`Langlands.Automorphic.Unramified.CyclicOrbitInductionComparisonStatement`).

Sources: G. Henniart and R. Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), 131–192, §8.11 and §8.13, printed pp. 177–179; H. Jacquet
and J. A. Shalika, *On Euler products and the classification of automorphic forms II*, Amer. J.
Math. 103 (1981), 777–815, Theorem 4.4.
