# Stable restriction in auxiliary coordinates

MW III.2.5, pp. 334–335 restricts functions on the auxiliary central extension with character $\lambda_1$ to the fibre over $d$. `AuxiliaryFibreStatement` treats the non-archimedean case with the Haar lines trivialized. Its two `StableSpace` arguments include a downstairs group, an auxiliary group, a central character and the measures used on each regular orbit.

The hypotheses specify closed embeddings of the two point spaces compatible with projection and central translations. On regular points the inclusion respects the downstairs action, identifies the geometric conjugacy classes and preserves the downstairs discriminant. The preimage condition on the neutral centralizers and `CommonFactor` express the comparison of the group and stabilizer measures. The latter also supplies representatives fixing the point for the extra quotient directions.

The conclusion constructs pullback on tests with inverse central character and compact support modulo the centre. It identifies individual normalized integrals and constructs the induced map of stable quotients, with its evaluation formula at every regular point. These are the stable evaluation data used in `TransferRestriction` when the auxiliary rows correspond under the inclusion.
