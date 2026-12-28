# The principal term in the connected discrete formula

Arthur, *The Endoscopic Classification of Representations*, §3.2,
p. 134, isolates the quasisplit stable term in the unnumbered difference
following (3.2.3). The general coefficient appears in (3.2.4) on p. 135.
`HeckePrincipalStatement` gives the coefficient
calculation for the ordinary setting and its consequence for the full
sum. The calculation applies to every representative whose embedded
group is the untwisted ambient group.

## Normalization

`HeckePrincipal.untwisted` computes the component order $|\pi_0(\kappa_G)|$.
Its reciprocal is the first factor in (3.2.4).
The twist is the identity, so the centralizer condition is automatic.
Taking the neutral component a second time leaves it unchanged, giving
order one. For a principal datum the two dual groups coincide. Centralizing
the embedded group implies centralizing the dual group, giving ellipticity.
Every automorphism lies in the inner kernel and the entire fixed centre
lies in the ambient fixed centre. Thus `outer` and `barred` each give
order one.

For any `GlobalData` the two coordinate descriptions of the centre may
still differ. `equal_kernels` uses `CoefficientProof.kernelOrder_eq` with
conjugator one, equality of centres and the splitting of the datum.
Finiteness of the kernel and its identity element give a positive order,
so its ratio with itself is one. Substitution in `arthurCoefficient`
proves `unit`. A realized representative of the principal class is again
principal by equivalence of data. `Setting.iota_eq` therefore gives
`iota_principal` whenever this class is present, and `iota` for every
`IsSelf` index.

## The full sum

At a site and a nonnegative real radius, assume `HeckeAuxiliaryRead.Conditions`
(lower nullity, zero shifts on the outgoing links and stability of the
immediate target residuals), relevance of the principal datum in the
quasisplit case, and `HeckeDiagram.Comparison` in the nonquasisplit case.
Use compatible evaluation charts on the proper links. For every site test,
choose any source tensors representing it and any matching target tensors.
The sum over the elliptic relevant classes, with coefficients `Setting.iota`,
has value the ordinary distribution on that test. A proper summand reads
the target residual on the transferred test. A self summand reads the
source residual, with coefficient one. This is the specialization of
`HeckeAuxiliaryRead.full_sum` using the ellipticity and normalization
above. The statement retains the indicated stabilization and transfer
hypotheses. This module proves the coefficient lemmas and states the
combined result.
