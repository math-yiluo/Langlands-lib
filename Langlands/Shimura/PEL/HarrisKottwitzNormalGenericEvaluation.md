# Evaluation of the generic normal Harris coefficient

The theorem `cmHarrisNormalLefschetzGenericCoefficient_sectionEvaluation` computes the
section map of the generic normal correspondence in any pair of lifts that agree in the
intermediate stage coefficient cover. In these coordinates the map is induced by
`cmHarrisNormalLefschetzTorsionCoefficient`, the scaled transporter on the torsion modules
followed by reduction of the inclusion of coefficient lattices, with the weight \(m^e\)
from the reverse leg.

The proof identifies the forward map at each stage using
`cmHarrisArithmeticTransporterNatTrans_app` and unfolds the reverse map as transport
of the lattice inclusion. It then applies
`EtaleTransportDatum.weightedComposite_sectionEvaluation`.
