# Units and framed line bundles on a normalized curve

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §5.1, p. 90, describes the Picard pullback for a reduced
spectral curve. `NormalizationUnitsStatement` takes the underlying
geometric situation as its hypotheses. The curve is reduced, projective
and pure of dimension one over an algebraically closed field. Several
components are allowed. The map `ξ` satisfies `IsCurveNormalization`.
No choice of a polynomial cutting out the curve is needed for this part.

The statement asserts essential surjectivity of pullback on actual line
bundles. An object of its kernel has a specified frame on the normalization.
The type `Picard.RigidifiedLineBundle ξ` retains this frame. To distinguish
such objects, form the monomorphism of Zariski sheaves
\(\mathcal O_Y^\times\to\xi_*\mathcal O_Z^\times\). `Sections` takes
global sections of its **sheaf cokernel**. A representative of a section
may require different units over different opens.

The asserted map to `Sections` is onto, identifies two objects exactly
when they are isomorphic as framed lines, and carries tensor product to
addition in this group of units written additively. `Describes` specifies
its local meaning. Near each point of the curve there is a unit upstairs
representing the restricted section. On that open the framed line is
isomorphic to the trivial line with its pulled-back frame multiplied by
the given unit. This convention uses a frame from the structure sheaf to
the pulled-back line. The statement does not address representability or
dimension of the kernel.
