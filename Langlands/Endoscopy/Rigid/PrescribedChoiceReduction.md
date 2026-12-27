# The trivial twist in (5.1) under prescribed choice existence

`Langlands.Endoscopy.Rigid.rigidFactorTrivial_of_prescribedChoices` gives a conditional
version of the comparison at the beginning of the proof of Proposition 5.6 in T. Kaletha,
*Rigid inner forms of real and p-adic groups* (2016), §5.3, pp. 601–602. It uses the
unprimed convention of (5.1) and the invariant of Langlands and Shelstad, *On the
definition of transfer factors* (1987), §3.4.

## Inputs

Over a nonarchimedean local field of characteristic zero, the local invariant is the one
used in Tate–Nakayama duality. The torus family satisfies `IsKalethaTorusFamily` and the
level projections are surjective. A refined datum lies above the standard datum `D`.
The factor `Δ` satisfies `IsTransferFactorAt` with an admissible choice `c'` at its
normalizing pair. This last witness is essential because the normalization quantifies
over choices at that pair.

The remaining input `hchoices` concerns the fixed transfer data. For maximal tori
$i_S:S\to G$ and $i_H:T_H\to H$, an admissible isomorphism $f:T_H\to S$ and a point
$\delta_H\in T_H(F)$ with $\delta=i_S(f(\delta_H))$ strongly regular, it supplies the
auxiliary data of an admissible `QuasiSplitChoice` at $(i_H(\delta_H),\delta)$. The
tori, inclusions, embedding and point in that choice are precisely the ones prescribed.
The theorem assumes this existence and does not construct the auxiliary data from Weil
group or Artin data.

## Proof

Unpack `IsRigidFactorValue` and `IsRigidFactorTerms` at the trivial twist. The inclusion
of $S(K)$ identifies it with the centralizer of $\delta$ via the bijection $\kappa$.
Thus `isStronglyRegularPoint_of_centralizer` in [StronglyRegularTerms](StronglyRegularTerms.md)
allows application of `hchoices` on this very $S$. The resulting choice $c$ has
`c.imageInG` equal to $\delta$, and the compatibility of the map $\bar S\to\bar H$
with $f$ applies directly to `c.embedding`.

Apply [transferFactor_stableConjugate](StableConjugateFactor.md). For the rational point
$\delta_0=g\delta g^{-1}$ in the given stable conjugacy data, `IsQuasiSplitChoice.of_conj`
transports admissibility using $g^{-1}$, keeping $c$ fixed. Comparing both evaluations with
the same normalizing choice $c'$ gives

$$
\Delta(\gamma_H,\delta_0)=\Delta(\gamma_H,\delta)
\frac{\Delta_{III_1}(\delta_0;c)}{\Delta_{III_1}(\delta;c)}.
$$

The denominator is one. The numerator is the inverse of the rigid pairing by
[the invariant calculation](DeltaIIIOneReduction.md), which uses the restriction of the
rigid pairing to Tate–Nakayama in [InflationPairing](InflationPairing.md). The result is
exactly the value $a b^{-1}$ in `IsRigidFactorValue`. The primed convention uses $a b$
and is outside this theorem.
