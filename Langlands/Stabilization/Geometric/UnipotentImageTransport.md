# Detecting a transfer image after a change of tests

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 18–22, compares geometric expansions using changes of central
extension and common smaller auxiliary groups. For reindexing the stable
terms of *A stable trace formula I*, §7, (7.3)–(7.4), it is useful to
compare the image of an individual auxiliary label. The following
argument uses the local and transfer data of `Descent.EllipticTransport`
over a number field in universe zero.

`BasisTransport.imageBlocks` places a single extended basis vector in its
own semisimple part, or gives the zero family when the image is absent.
This family is finite on supports, and its block sum evaluates the vector.
At a given part and index its coefficient is nonzero exactly when the
optional image equals that index with that part. For two such families
agreeing on corresponding admissible tests, `BasisTransport.compare`
identifies the blocks on allowed parts, using the Weyl constant and local
variation. `repr_B` then identifies the individual coefficients.

`EllipticTransport.label` identifies the stable label sets by equality of
the smaller settings supplied by the proper comparison. Choose transfers
of a test and of its lift. For an admissible test the transferred
representatives differ by a stably null function on the common auxiliary
group. The stable evaluations agree. The two basis matching identities
therefore give exactly the equality of block sums required above.
`EllipticTransport.image_iff` compares occurrence of each allowed source
coordinate with occurrence of its transported coordinate. The argument
uses neither equality of the invariant trace forms nor an assertion that
images on disallowed parts have been determined.
