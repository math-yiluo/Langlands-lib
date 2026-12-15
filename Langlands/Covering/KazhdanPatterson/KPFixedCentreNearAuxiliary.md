# Auxiliary elliptic tests on the near spectrum

`KPTraceCoverData.HasKPAuxiliaryDiscreteSeries` asks for an irreducible,
essentially square-integrable ordinary model of the local component of the
cuspidal realization. This is the ordinary elliptic hypothesis at an
auxiliary place in the application of Flicker–Kazhdan (1986), §28.

`near_auxiliary_prescription` proves that at such an auxiliary place the
indicator of any one covered type of the near models is a
`HasKPSlicedPrescription` over regular elliptic powers. The central character
is required to be unitary. There is no supercuspidality condition on the
selected type.

The proof uses uniqueness of the ordinary component to transport essential
square integrability to the source witness. For competitors, the model
condition supplies the ordinary witnesses and their square integrability.
All lifts have the same restricted full central character. For any set of
indices representing finitely many covered types, `exists_kpEllipticIndicatorPair`
produces a test with ordinary traces equal to the indicator on those indices.
Multiplying the covered test by the inverse of `kpTraceTransferFactor` gives
that same value on the covered side. Its support remains over regular elliptic
powers. The single-type case supplies the nonvanishing detector.
