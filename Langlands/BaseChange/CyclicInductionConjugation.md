# Conjugation of the inducing element

`CyclicInductionMatchingConjugationAt F E b` says that the cyclic
induction matching identity `KappaMatchAt` is invariant under
conjugation in the inducing group.

## Statement

`F` and `E` are `p`-adic fields in independent universes. `E` is a
finite extension of `F`, compatible with the `ℚ_p`-structures, and `b`
is an `F`-basis of `E` indexed by `Fin d`. Let `κ : F^× → S¹` be a
character whose kernel is the norm subgroup of `E^×`. Let `σ` be an
`F`-automorphism of `E` and `e ∈ E`; these enter only through the
transfer factor. Let `μG` and `μH` be left-invariant measures on
`GL_{md}(F)` and `GL_m(E)`, and `φ`, `f` functions on these groups.
Let `x, γ ∈ GL_m(E)`, with the restriction of `γ` to `F` regular
semisimple. If `KappaMatchAt b κ σ e μG μH φ f` holds at `x⁻¹ γ x`, it
holds at `γ`. The theorem `cyclicInductionMatchingConjugation` proves
this.

## Proof

**Transfer factor.** The Library theorem
`inductionTransferFactor_conj b κ σ e γ x` (module
`CyclicInductionRegularFactor`) shows that the transfer factor is
unchanged when `γ` is replaced by `x⁻¹ γ x`: the Weyl discriminants of
`γ` and of its restriction are conjugation invariant, and each
entrywise Galois conjugate of `x⁻¹ γ x` is conjugate to the
corresponding conjugate of `γ`, so the cyclic product of resultants is
unchanged.

**Measures.** Fix the data of `KappaMatchAt` at `γ`. These are
Haar measures on the centralizers of `γ` and of its restriction `g`,
right invariant and with the same image in `GL_{md}(F)`. There are also
compatible quotient measures. Let `y` be the restriction of `x`, so the
restriction of `x⁻¹ γ x` is `y⁻¹ g y`. The proof transports each
centralizer measure by `twistedCentralizerConj` and each quotient
measure by `twistedQuotientConj`. On centralizers these maps are `t ↦ x⁻¹ t x`
and `t ↦ y⁻¹ t y`; on quotients they translate representatives. The Library results
`map_twistedCentralizerConj_isMulRightInvariant` and
`isCompatible_twistedQuotientConj` show that the transported measures
are again right-invariant Haar measures with compatible quotients.
Restriction of scalars intertwines the two conjugations, so the
transported centralizer measures again have the same image in
`GL_{md}(F)`.

**Orbital integrals.** The hypothesis at `x⁻¹ γ x` applies to the
transported data. `twistedOrbitalIntegral_twistedQuotientConj` shows
that the ordinary orbital integral of `f` is unchanged. For the
`κ ∘ det`-weighted integral, the change of variables on the quotient
replaces a representative `t` by `y⁻¹ t`, so the weight
`κ(det t)` becomes `κ(det y)⁻¹ κ(det t)`. The multiplier
`κ(det y)⁻¹` is `1` because `det y` is the norm of `det x`
(`determinant_restrictionEmbedding`) and `κ` is trivial on norms. `κ ∘ det` is trivial on both
centralizers by
`kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding`, so both
weighted integrals are defined by the same branch of
`kappaOrbitalIntegral`.

## Source

The reduction "les deux membres de l'égalité sont invariants par
conjugaison sous H" opens the proof of Waldspurger, *Sur les intégrales
orbitales tordues pour les groupes linéaires : un lemme fondamental*,
Canad. J. Math. 43 (1991), Théorème VIII.5, p. 894. The transfer factor,
the matching relation with one measure on the common centralizer, and
the conjugation behaviour of the twisted orbital integral are those of
Henniart–Herb, *Automorphic induction for GL(n) (over local
nonarchimedean fields)*, Duke Math. J. 78 (1995), 3.2–3.6 and Remark 2
of 3.6, pp. 139–141.
