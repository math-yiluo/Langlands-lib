# Test functions killing properly induced twisted traces: the reduction

The module `Langlands.BaseChange.ProperInducedVanishingOrbitalReduction` proves
`properInducedVanishingOrbital_of_descent_of_density`. It derives
`ProperInducedVanishingOrbitalStatement.{u, v, uW}` from two propositions:

- `TwoBlockTwistedOrbitalDescentStatement.{u, v}`, the pointwise descent of twisted orbital
  integrals at a regular two-block Levi representative (Henniart–Lemaire 2011, II.4.5 (1));
- `TwistedTemperedOrbitalDensityStatement.{u, v, uW}`, the twisted tempered density theorem
  on `GL_m(E)` (Arthur–Clozel 1989, Chapter 1, Proposition 2.7).

The proof is direct, as in Arthur–Clozel 1989, Chapter 1, proof of Lemma 2.12 (ii), printed
p. 19, which invokes the descent of the proof of Proposition 2.7 directly from the vanishing
of the properly induced traces. Henniart–Lemaire 2011, II.5.14, proof of Proposition 2 (2),
printed pp. 116–117, reach the same conclusion by contradiction from a nonzero orbital
integral, using the character descent formula II.4.5 (2).

## Proof

Fix `F`, `E`, `σ`, `l`, `r`, a Haar measure `μ` on `GL_{r+1}(E)` and a Schwartz–Bruhat
function `φ` satisfying the hypothesis of the statement. Let `δ` be σ-regular and not
σ-elliptic, with a right Haar measure `μδ` on its σ-centralizer and a compatible quotient
measure `νδ`.

1. `exists_levi_twistedOrbitalIntegral_of_not_sigmaElliptic`, applied to the descent
   proposition, gives `k` with `0 < k < r + 1` and the two-block shape
   `B = twoBlock (r + 1) k`. It also gives `m ∈ M(F)` and `d ∈ M(E)` with regular semisimple
   blocks `m_i` and exact block norms `cyclicNorm σ l (d i) = baseChange F E _ (m i)`. Finally
   it gives measures `μHM`, `νM` compatible with `orbitalDescentLeviHaar E B` and the
   identity
   `O_δ(φ) = μ(GL_{r+1}(𝒪_E)) · c · O_d(φ_{P,σ})`. Here
   `φ_{P,σ} = normalizedTwistedParabolicConstantTerm E B σ φ` and
   `c = twistedOrbitalDescentFactor σ B d`.
2. Each block `d i` is σ-regular: the norm of `d i` is `baseChange (m i)` itself, so `d i` is
   norm-associated with the regular semisimple `m i` through the identity matrix.
3. Since `B` has two blocks, the hypothesis of the statement applies to `B`. By
   `twistedDistribution_blockTensor_constantTerm_eq_zero` (module
   `Langlands.BaseChange.ProperInducedTraceBridge`), the twisted traces of all tensor
   products of irreducible admissible tempered σ-stable block representations vanish at
   `φ_{P,σ}`, for the Levi measure `orbitalDescentLeviHaar E B`.
4. `leviTwistedTemperedOrbitalDensity` (module
   `Langlands.BaseChange.LeviTwistedTemperedOrbitalDensity`), applied to the density
   proposition, turns this into `O_d(φ_{P,σ}) = 0`. The measures are `μHM`, `νM`, and step 2
   supplies the regularity hypothesis.

Hence `O_δ(φ) = 0`. No separate case `r = 0` is needed: step 1 would produce `0 < k < 1`,
so every σ-regular element of `GL_1(E)` is σ-elliptic.

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011): II.4.5 and II.5.14, Propositions 1 and 2
  with proofs (printed pp. 86–88 and 114–117).
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
  Trace Formula*, Annals of Mathematics Studies 120 (1989): Chapter 1, Proposition 2.7 and
  its proof (printed pp. 15–17) and Lemma 2.12 and its proof (printed p. 19).
