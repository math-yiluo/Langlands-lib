# Normalized products of tempered representations

`Langlands.AllFieldBZ.Classification.TemperedProductPreservationStatement`
is the temperedness assertion following Kudla's (2.2.2). It ranges over
nonarchimedean local fields given by instances and ordered block shapes of
positive total rank, with the field and the complex vector spaces in
universe zero. For irreducible tempered block representations, the
normalized product is tempered. This statement isolates the analytic
conclusion. It leaves out irreducibility of the product and the separate
identification in (2.2.2) with a product of discrete series.

For each factor and for the product, `IsTemperedModCenter` is required
for every Haar measure on the Borel quotient by the full center of the
corresponding general linear group. This includes admissibility, a unitary
central character and membership of the absolute smooth matrix coefficients
in `L^(2+ε)` for every real `ε > 0`, as in §2.2. The normalized product
uses `LocalFieldData.ofInstances F`, positive square root of the upper
parabolic modulus in the covariance law, and right translation. No
square-integrability hypothesis is imposed on the factors.

The source is S. S. Kudla, *The local Langlands correspondence: the
non-archimedean case* (1994), equations (1.1.3)–(1.1.4), p. 368,
and §2.2, pp. 372–373, especially the conclusion just after (2.2.2).
The retained volume `Jannsen-Kleiman-Serre--Motives Part II (proceedings)--1994.pdf`
has source ID `kudla-1994-local-langlands-nonarchimedean` and SHA-256
`0e1f9bc9986fc136081f0eed1aaafb50302acacb5a23e9538581f2f5b533198b`.
