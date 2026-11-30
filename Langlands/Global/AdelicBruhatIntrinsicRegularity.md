# Regularity after Bruhat transport and intrinsic restriction

## Statement

Fix a standard parabolic family `fam` of `G`, standard indices `I` (inducing) and
`J` (target), standard Bruhat constant-term data `b` for this pair, and a Bruhat
cell `w : b.Index`. The cell has a target intersection parabolic inside the
parabolic of `J`, and `b.transportedParameter w` carries the complex parameters of
the inducing parabolic to those of the target intersection. The intrinsic
regularity condition `IsIntrinsicRegularParameter` for the target intersection is
the regularity of the restriction of a parameter to the corresponding standard
parabolic of the Levi `M_J` (module `AdelicIntrinsicRelativeEisenstein`).

`BruhatIntrinsicRegularityStatement` asserts: for every real `R` there is a real
`R'` such that every parameter `λ` of the inducing parabolic that is regular with
constant `R'` (for the standard root presentation of the inducing parabolic) has
a transported parameter `b.transportedParameter w λ` that is intrinsically regular
with constant `R`.

The statement has no further hypotheses; the relative Weyl group of the maximal
split torus is assumed finite through a `Fintype` instance.

## Proof

By `isIntrinsicRegularParameter_iff`, intrinsic regularity is a family of
inequalities indexed by the positive roots `χ` of the torus in `M_J` whose
restriction to the split component of the intrinsic parabolic is nonzero: `R` is
less than the intrinsic form of the transported real parameter paired with `χ`.

For such a `χ`, the inverse of the minimal Weyl representative of the cell sends
`χ` to a positive root of `G` (`inverseWeyl_mem_positiveRoots`), and this root has
nonzero restriction to the split component of the inducing parabolic
(`inverseWeyl_restrict_ne_zero`): if it paired to zero with the standard
cocharacter of the source, `χ` would lie in the positive monoid of the target
intersection, which the intrinsic split component annihilates. So the image is a
root of the unipotent radical of the inducing parabolic, and regularity of `λ`
gives `R' <` its form with the real part of `λ`. The ambient form of the
transported parameter paired with `χ` equals the form of `λ` paired with that
image root (`torusForm_transportedParameter`), and
`exists_intrinsic_rootForm_factor` gives the intrinsic form as a positive multiple
`c_χ` of the ambient one. Since there are finitely many roots `χ`, the choice
\(R' = \sum_\chi \max(0, R/c_\chi)\) satisfies every inequality.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107,
§4.1, pp. 16–17: the formula (4.2) for the constant term, valid for generic `λ`,
has terms `E^Q_{Q_s}(·, M(s, λ)φ_{P_s}, sλ)`, relative Eisenstein series at the
Weyl-transported parameter `sλ`. For the Library's standard Bruhat data, the
comparison proved here puts the transported parameter in any prescribed intrinsic
regularity chamber once the source parameter is sufficiently regular. The relative
continuation theorem (`IntrinsicRelativeEisensteinStatement`, in the module
`AdelicIntrinsicRelativeEisenstein`) supplies agreement with the convergent
defining sums and their summability for square-integrable inducing data under its
stated analytic hypotheses.
