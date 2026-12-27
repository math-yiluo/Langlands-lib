# A common added place for the identity parts

This is a reduction for the return to the original places in the
unipotent comparison of James Arthur, *A stable trace formula III*, §9,
pp. 128–131. It combines the enlargement and rearrangement mechanisms of
*A stable trace formula I*, §2, pp. 30–34 and §10, pp. 139–140. The
cofinite argument here is a derived construction.

`IdentityFamily` fixes the original integral data for each identity case
at the given set of places. It takes ordinary interval data on a cofinite
domain, subject to agreement of the levels at the new place. `almost_ready`
derives simultaneous agreement for the ambient case and the proper Levis
from their level products. `spherical` identifies the unit for the
ambient raw level and `inputs` applies the ordinary interval construction
at each such place. The identity auxiliary cases are obtained from toral
images and the lower families of the same resolved system. The sources at
the enlarged cases use its lower families and the Hecke traces at the
added place.

`HasClasses` is a separate hypothesis on each case and its immediate
auxiliaries. It asks, away from a finite set, for the embeddings and
orders of the source geometry, the restriction column identities and
omission criteria, and the local extension classes. These conditions
precede restriction to nonzero coefficients. The domain for this
hypothesis may differ from the ordinary domain.

`HasClasses.common` inducts on an upper bound for the induction rank.
The recursion statement lowers the rank on each proper auxiliary.
Finiteness of the representatives permits the intersection of their
cofinite sets with the two sets for the current case. `Good` retains
the witnesses for every branch at that same place.

`goodPlace` uses the levels with such witnesses as its family closed
under auxiliaries. Uniqueness identifies the requested identity part.
For each level, after the stable source conditions are supplied, the
extension classes give the rows and added-place identities and the
restriction columns give the transport. `HasClasses.returns` removes
the original places and applies this construction with the interval
inputs, obtaining return data for cofinitely many finite places. It
assumes the interval family, the class comparisons and the indicated
coefficient, local and projection statements. It does not establish the
existence of these analytic or geometric data.
