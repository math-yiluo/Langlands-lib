# A parameter outside the supported stable labels

`AbsentTransferStatement` specializes the stable input in `EllipticTransfer`
to an empty copy type. It is a derived support observation in the comparison
of the full discrete space with packet occurrences in Arthur, *The
Endoscopic Classification of Representations*, Theorem 1.5.2, pp. 45–46,
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, Theorem 2.5.2, pp. 34–35. The comparison uses a common
set of ambient labels across the simple sites. A given label can be
absent from a particular site.

Fix the level and a transferred class. Assume that the component group has
exponent dividing two and the copy type is empty. Supply finite groups and
natural numbers on the active data so that each weight is the product of
the reciprocal of its number and the reciprocal of its group order. For
every symmetric level test and each active datum require a matching test
with no index in the support of its stable row transferring to this class.

Then `LocalPacket.StableAt` holds for any of the indicated Haar
factorizations. The label exclusion is imposed before summing coefficients
that transfer to the same class. Vanishing of their sum alone is a weaker
condition. This result concerns only the stable rows. In the application
of `EllipticTransferStatement`, ellipticity or emptiness of the selected
proper inducing spaces is still required.
