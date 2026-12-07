# Siegel-set decay of wave packets of Eisenstein series

Module `Langlands.Global.AdelicWavePacketSiegelDecayProof`, namespace `Langlands.Global`. It
proves

```lean
theorem wavePacketSiegelDecay : WavePacketSiegelDecayStatement
```

with the statement exactly as defined in
[`AdelicWavePacketRapidDecaySiegelReduction`](AdelicWavePacketRapidDecaySiegelReduction.md),
without further hypotheses. Let `F` be a number field and `G` a connected reductive group over
`F`. Let `K` be a maximal compact subgroup of `G(𝔸)` with `P₀(𝔸)K = G(𝔸)` for some minimal
parabolic `P₀`, and let `rho` be a closed matrix embedding. Let `Θ` be a wave packet in the sense of
`IsWavePacket` (see [`AdelicWavePacketCompletenessReduction`](AdelicWavePacketCompletenessReduction.md)),
`Θ(g) = ∫ ∑_j c_j(x) E_j(i e(x))(g) d(spectralMeasure n)(x)`. Here `P` is any presented parabolic
of `G` with `P(𝔸)K = G(𝔸)`. It need not contain `P₀` or the minimal parabolic of a Siegel setup.
The `v_j ∈ A^2_P` form a finite family, and the coefficients `c_j` are smooth and compactly
supported. Each `E_j` is meromorphic on a domain containing `i𝔞_P^*` and agrees with the
Eisenstein series `E(v_j, λ)` for sufficiently regular `λ`. Then `Θ` is continuous and left
`G(F)`-invariant. For every algebraic Siegel setup, compact factors, threshold `t`, compact set
`Ω` and `n`, there is a `B` such that
`‖Θ(x)‖ ≤ B · siegelModulus(a)^{1/2} / adelicLogHeight(x)^n` at every point `x` of the Siegel
domain with torus coordinate `a`.

This is the estimate (5.2) in P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426
(2023), 109107, in the proof of Proposition 5.4 (pp. 20–21), registered as
`delorme-2023-spectral-theorem-langlands`. Delorme states it for a standard parabolic `P`, one
containing the fixed minimal parabolic, with a single `φ ∈ A^2_P` and one coefficient `a`. The
Lean statement covers the general packets above.

## The proof

The theorem is a composition of Library theorems; the module contains no other argument.

1. **Weak constant-term approximation on cones.**
   `eisensteinWeakConstantTermApproximationReduction` derives
   `EisensteinWeakConstantTermApproximationStatement` from two inputs. The first is
   `eisensteinConstantTermDecay`, which bounds `E − E_Q` on cones (Delorme, Lemma 3.1, after
   Mœglin–Waldspurger, Lemma I.2.10). The second is `eisensteinConstantTermWeakApproximation`,
   which approximates `E_Q` by finitely many weak constant-term components with an
   exponentially small remainder (the bound for `E_Q − E^w_Q` in the proofs of Delorme's
   Lemmas 5.1–5.3). The reduction adds the two bounds:
   `E − ∑ c_q Φ_q = (E − E_Q) + (E_Q − ∑ c_q Φ_q)`
   (see [the reduction](AdelicEisensteinWeakConstantTermApproximationReduction.md)).

2. **Chamber decay.** `wavePacketChamberDecayReduction` turns that approximation into
   `WavePacketChamberDecayStatement`, using two further inputs. The first is
   `eisensteinUniformTemperedness` (Delorme, Proposition 4.1). The second is
   `SiegelChamberGeometryStatement`, given by the pair of height bounds
   `⟨standardParabolicConeHeight, siegelChamberHeightComparison⟩`. On each cone, the weak
   approximation leaves an exponentially small remainder and a finite sum of polynomially
   bounded components that obey a spectral shift law. `standardParabolicConeHeight` supplies
   a parabolic height that grows linearly in the cone radius. Finite differences in spectral
   directions, with that height as their phase, give inverse powers of the radius after
   integration over the compactly supported coefficients. In the central directions, the
   corresponding inverse powers come from the ambient phase law of the Eisenstein series along
   the rational characters of `G` (`ChamberDecay.eisenstein_ambient_phase`), combined with
   finite differences and the polynomial bound from uniform temperedness. Uniform temperedness
   also gives the bound on the part of the chamber where the cone radius is bounded. Finally,
   `siegelChamberHeightComparison` bounds the logarithmic height by these coordinates, so
   high enough powers give the bound in `adelicLogHeight`
   (see [the chamber estimate](AdelicWavePacketChamberDecayReduction.md)).

3. **From chambers to Siegel domains.** `wavePacketSiegelDecay_of_jointRootHyperplane` takes
   `eisensteinJointRootHyperplane` (universe `0`) and the chamber decay. It obtains joint
   continuity of the continued Eisenstein series on the imaginary axis from the jointly
   continuous root-hyperplane form of the continuation
   (Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
   J. Amer. Math. Soc. 37 (2024), Theorem 2.3 and the corollary in §8.6). By compact support
   of the coefficients this gives continuity of the packet. Left `G(F)`-invariance passes from
   the Eisenstein series to the packet. The Siegel point reduction then moves the chamber
   factor past the unipotent and Levi factors of a Siegel point. The Levi factor commutes with
   it, and the conjugated unipotent factors lie in a fixed compact set, so the chamber
   estimate gives the bound at the same adelic point
   (see [the joint continuity reduction](AdelicEisensteinImaginaryJointContinuityReduction.md)
   and [the Siegel point reduction](AdelicWavePacketSiegelDecayReduction.md)).
