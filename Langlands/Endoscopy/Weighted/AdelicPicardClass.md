# The Picard class of an adelic transition

Work on the geometric curve $X_{\bar k}$ with the pullback $H$ of the
commutative group $J$ and an unframed Picard representation $P$ over $k$.
Assume $H$ is flat and locally of finite presentation. Use a diagram of
generic and disc frames on this curve. Let $e$ be a homomorphism from a
group $M$ into the product of the groups of points of $H$ on the punctures.
In the adelic application $e$ records the local entries.

`GeometricPicard.project` assumes that every $e(a)$ is realized by a bundle
and that a bundle with transition $1$ has a global section. It maps $a$
to the class in $P(\bar k)$ of any realization. Indeed a global section
trivializes a torsor. Evaluation identifies the contracted product of an
inverse torsor and the original torsor with the trivial torsor, so inversion
of torsors gives inversion of Picard points. If two bundles realize the
same tuple, the first times the inverse of the second realizes $1$ and
therefore has trivial class. This proves independence of choices. Pairing
frames in a contracted product gives the multiplicativity of the map.

Write $\Delta$ for restriction from the generic test and $K$ for the
image of all disc sections of $H$. The formula `project_ker` is
$$
\ker(\mathrm{project})=e^{-1}(\operatorname{im}\Delta\cdot K).
$$
By the classification of geometric Picard points a bundle of trivial
class is isomorphic to the trivial torsor. Transporting its frames across
that isomorphism and using `FrameDiagram.realizes_trivial` proves the
forward inclusion. Conversely such a tuple has the trivial torsor as
one realization.

If every bundle admits frames with transition in the image of $e$,
`project_surjective` follows from surjectivity of the classifying map.
For finite $k$, if coefficient pullback takes realizations of $e(a)$ to
realizations of $e(\sigma a)$, `project_frobenius` identifies the induced
action with geometric Frobenius by naturality of bundle classification.
