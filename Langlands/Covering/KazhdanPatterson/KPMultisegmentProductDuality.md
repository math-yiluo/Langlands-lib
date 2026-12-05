# Smooth duality of ordered segment products

For an enumeration \(\Delta_1,\dots,\Delta_k\) of genuine cuspidal
segments, this module shows that the smooth dual of
\((Z(\Delta_1)\times\dots\times Z(\Delta_k))_\omega\) is
\((Z(\Delta_1^\vee)\times\dots\times Z(\Delta_k^\vee))_{\omega^{-1}}\), in
the same order. The same holds with \(L\) in place of \(Z\). It assumes the
segment identities \(Z(\Delta)^\vee_\omega=Z(\Delta^\vee)_{\omega^{-1}}\) and
\(L(\Delta)^\vee_\omega=L(\Delta^\vee)_{\omega^{-1}}\) for the segments of the
enumeration.

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\) has
\(n\)-th power \(1\). For every rank \(s\), the cover of
\(\mathrm{GL}_s(F)\) is defined by the cocycle
`(K s).pointwiseMul (determinantTwist H c)`, and `D s` is an open local
splitting of it. `ε` is a faithful character of \(\mu_n(F)\) fixing the
genuine representations.

For a cuspidal segment \(\Delta\) of degree \(r\), a character \(\omega\) of
the centre of the cover of \(\mathrm{GL}_r(F)\) and a genuine
representation \(Z\), `IsKPSegmentSocle … Δ ω Z` says the following. For
some comparison of cocycles `m` and some metaplectic tensor product
\(\tau\) of the members of \(\Delta\) for \(\omega\), \(Z\) is the irreducible
socle (`IsIrreducibleSocle`) of the normalized induction of \(\tau\).
`IsKPSegmentHead` is the same with the irreducible head. The Library
statement `KPSegmentContragredientFormulas … Δ` (module
`KPSegmentContragredientStatement`) collects the identities of
Proposition 7.2 for \(\Delta\). In particular, its socle clause says that
\(Z^\vee\) satisfies `IsKPSegmentSocle` for the dual segment and
\(\omega^{-1}\) whenever \(Z\) satisfies it for \(\Delta\) and \(\omega\). Its
head clause says the same for `IsKPSegmentHead`.

For an enumeration `d : KPMultisegmentOrdering … ε r`,
`d.IsSocleProduct ω Q` (module `KPMultisegmentProduct`) says the
following when `d` is nonempty. There are representations \(\pi_i\) with
`IsKPSegmentSocle … (d.segments i) ωᵢ (π i)` for some \(\omega_i\), and a
metaplectic tensor product \(\tau\) of the \(\pi_i\) for \(\omega\) on the
Levi of the shape `d.shape` (block sizes \(\deg\Delta_i\)). Moreover \(Q\)
is isomorphic to the normalized induction of \(\tau\).
`IsCosocleProduct` uses `IsKPSegmentHead`. `d.contragredient` (module
`KPMultisegmentDualOrdering`) enumerates the dual segments in the same
order at \(\varepsilon^{-1}\).

## Results

- `IsKPSegmentSocle.isAdmissible`: if `IsKPSegmentSocle … Δ.val ω Z`, then
  \(Z\) is admissible.
- `IsKPSegmentHead.isAdmissible`: if `IsKPSegmentHead … Δ.val ω L`, then
  \(L\) is admissible.
- `KPMultisegmentOrdering.IsSocleProduct.contragredient_of_pos`: let `d` be
  nonempty, and let `KPSegmentContragredientFormulas` hold for every
  segment of `d`. If `d.IsSocleProduct ω Q`, then
  `d.contragredient.IsSocleProduct ω⁻¹ Q.contragredient`, and \(Q\) is
  admissible.
- `KPMultisegmentOrdering.IsCosocleProduct.contragredient_of_pos`: the same
  for `IsCosocleProduct`.

## Proof

**Admissibility.** The ascending induction of a segment with admissible
base is admissible (`KPSegment.ascendingInduction_isAdmissible`); the base
is admissible by `KPCuspidalSegment.base_isAdmissible`. A representation
that embeds into an admissible one is admissible
(`isAdmissible_of_injective`). A quotient of an admissible representation
of the cover is admissible (`isAdmissible_of_surjective_coefficients`, with
the compact open subgroups of `kpCover_compactOpenCofinal`).

**Products.** Let \(Q\cong i(\tau)\) with \(\tau\) a metaplectic tensor
product of \(\pi_1,\dots,\pi_k\). Each \(\pi_i\) is irreducible, since an
irreducible socle (or head) is irreducible. It is admissible by the first
part. The Library theorem `IsGenuineMetaplecticTensorProduct.contragredient`
shows that \(\tau^\vee\) is a metaplectic tensor product of the duals
\(\pi_i^\vee\) (`kpBlockContragredient`) for \(\omega^{-1}\), and
`IsGenuineMetaplecticTensorProduct.isAdmissible` shows that \(\tau\) is
admissible. Then \(i(\tau)\) is admissible
(`kpNormalizedInduction_isAdmissible`) and
\(i(\tau)^\vee\cong i(\tau^\vee)\)
(`kpNormalizedInductionContragredientIso`). Composing with the dual of
\(Q\cong i(\tau)\) gives \(Q^\vee\cong i(\tau^\vee)\). Finally, the segment
formulas show that \(\pi_i^\vee\) satisfies `IsKPSegmentSocle` (or
`IsKPSegmentHead`) for \(\Delta_i^\vee\) and \(\omega_i^{-1}\). The dual
enumeration has the same shape, so these data witness
`d.contragredient.IsSocleProduct ω⁻¹ Q.contragredient`. \(Q\) is admissible
as a representation isomorphic to \(i(\tau)\).

The module imports `KPSegmentContragredientProof` for its tactic
`kp_expand_aux_proofs`. The tactic replaces goal and hypothesis types by
definitionally equal ones in which auxiliary proof terms are unfolded.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).

- Corollary 4.7, p. 1065 (PDF p. 25): the equivalence defining the
  metaplectic tensor product (4.8) respects the contragredient.
- §5.1, p. 1067 (PDF p. 27): parabolic induction \(i_\beta\) preserves
  admissibility and commutes with the contragredient.
- Proposition 7.2, p. 1082 (PDF p. 42): the segment identities assumed
  here as `KPSegmentContragredientFormulas`.
- Theorem 7.5, p. 1084 (PDF p. 44): the products
  \(\zeta(\mathfrak m)_\omega=(Z(\Delta_1)\times\dots\times Z(\Delta_k))_\omega\)
  and \(\lambda(\mathfrak m)_\omega\).

The duality of the products is not stated separately in the paper; it
follows from these facts as above.
