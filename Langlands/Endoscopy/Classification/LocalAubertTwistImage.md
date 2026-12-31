# Stable quotient data for comparing two ordered twists

This is an internal application of simultaneous transfer to the comparison
in [LocalAubertTwistRows](LocalAubertTwistRows.md), for the twists of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §1.6 and
Remark 1.6.1 (pp. 21–22) and the ordered identity used in Theorem 5.4.1
(pp. 102–103).

On the original side, `StableValues` expresses the stable sums of the
partner principal rows by linear forms on the same stable quotient as the
ordered orbital evaluations. `Compatible` compares the changed test's
principal sums with these forms at a specified class, using the ratios from
the measured twist comparison. `StableValues.lift` takes a class satisfying
the local projection conditions. The projection criterion places the class
in the simultaneous image. `TransferCoordinate.backward` then gives a GL
preimage. Choosing a representative in the quotient gives **one** connected
test which has this principal preimage and gives the required evaluations
in both lists of rows.

`Atlas.TwistImage` uses a reference chart for the installed table and a
normalized chart for the original choice on the same atlas. It requires the
two determinant transports and local projection criteria. For each changed
normalized match at a supported test it assumes two compatible stable
classes satisfying the projection conditions, with product of their ordered
evaluations equal to the source row at every regular parameter.

`TwistImage.comparison` lifts the classes independently. Evaluation on the
pure tensor gives the required product, so the reference chart gives the
original table match. `Charts.ord_iff` converts this into the original
normalized match against the same source test. The two lifts also supply
both principal preimages and stable sum comparisons. `TwistImage.linked`
uses the determinant transport on these tests to obtain both principal
links. This criterion still requires the existence of compatible classes,
charts and measured comparisons. It does not infer decomposability of a
transfer from surjectivity onto a space of general tensors.
