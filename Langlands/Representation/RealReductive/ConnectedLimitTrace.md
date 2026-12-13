# Trace class and local characters of connected limits

For a connected limit of discrete series, `traceLinear` is the linear functional on slice tests that sends a test to the trace of its integrated action. The measurable structure can be any Borel structure on the zero group. The result requires neither irreducibility nor unitarity of the limit realization.

## Proof

The compact Cartan makes the zero group the full group. Consequently the discrete-series seed in the tensoring description is unitary on the full group. By `irreducibleUnitaryMultiplicity` its compact-type multiplicities are bounded by a constant times the dimension of the type. The limit is admissible by `isAdmissibleLC_of_isLimitOfDiscreteSeries`. Uniqueness of the compact and Lie actions identifies all three Harish-Chandra modules in the tensoring description with the canonical ones. `IsAdmissibleHilbertTensoringImage.hasKTypeMultiplicityBound` then gives the same kind of bound for the limit, multiplying the seed constant by the dimension of the finite factor.

Connectedness implies inner type, so `isTraceClass_integrated_sliceTest` applies with this bound. Linearity follows from `integratedOperatorLinear` and the trace identities on trace-class operators. After identifying the Borel structure with the canonical one, `exists_compactCartanLocalTraceCharacter` gives a continuous density on the regular set satisfying the compact Cartan character formula. Its trace identity is local, for tests supported sufficiently near a regular point.

For the multiplicity estimate, trace-class criterion and translation of discrete series, see A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), Theorems 8.1 and 10.2, printed pp. 205 and 334, and §XII.7, printed pp. 460–462. The argument here uses the Library's tensoring and local character theorems to obtain the local trace identity.
