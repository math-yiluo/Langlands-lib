# Specialization of λ-adic transporter pullback

The pullback leg of the Hecke correspondence in Kottwitz (1992), §5,
pp. 661–662, acts on cohomology through a transporter of CM levels and
its coefficient map. This module compares the generic transporter with
its geometric special-fibre pullback. The construction uses the Harris
coefficient systems and the specialization isomorphisms from
[`HarrisKottwitzAdicSpecialization`](HarrisKottwitzAdicSpecialization.md).

Let \(f:X\to Y\) be a morphism of scaled Harris CM levels. Let \(M_X\)
and \(M_Y\) be smooth proper coefficient models for their underlying
levels over the trait at a finite place \(v\) of the reflex field. A
morphism \(\Phi:M_X\to M_Y\) over the trait extends the scheme map of
\(f\) on the generic fibres. At each torsion stage,
`cmHarrisModelTransporterCoefficient` extends the scaled coefficient
map on the generic fibre to a map from the inverse image of the
coefficient sheaf on \(M_Y\) to the coefficient sheaf on \(M_X\).
It uses the inverse-image comparison for the generic-fibre square
and the two generic coefficient identifications. The dense-open
extension theorem for smooth trait models gives existence and
uniqueness since the target sheaf is finite locally constant.

`cmHarrisSpecialTransporterNatTrans` conjugates the underlying generic
cohomology transition by the stagewise specialization isomorphisms.
For a lift \(\Phi\) as above, `cmHarrisSpecialTransporterNatTrans_app`
identifies its components with the mixed pullbacks along the induced
map of geometric special fibres using the extended coefficients.
This follows from `cmHarrisScaledStageConj_specialization` and the
restriction identity of the extension to the generic fibre.

For \(\lambda\) above the rational coefficient place \(\ell\), the map
`cmHarrisSpecialTransporterLambdaPullback` takes the inverse limit of
this natural transformation, extends scalars to \(K_\lambda\), and
divides by \(r^{\operatorname{scale}(Y)-\operatorname{scale}(X)}\), where
\(r\) is the rational prime of \(\ell\). The theorem
`cmHarrisLambdaTransporter_specialization` proves that this is the
specialization of the map of the underlying transporter on the
λ-adic level functor. The limit comparison uses
`StagewiseTrace.forget_map_lim_map` to pass to the underlying modules of
the generic Galois actions. It then takes the limit of the conjugation
identity. Scalar extension preserves the resulting composition
identity and `cmHarrisLambdaLevelCohomology_map_hom_hom` gives the
normalization on the generic side.

**Reference.** R. E. Kottwitz, *On the λ-adic representations associated
to some simple Shimura varieties*, Invent. Math. **108** (1992), 653–665.
