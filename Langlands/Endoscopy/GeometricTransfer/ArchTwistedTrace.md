# Smooth complex coordinates for geometric semisimple support

This construction supplies continuous parameters for the archimedean
support and localization arguments of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.5.1–2, pp. 119–122.

For an `RCLike` field \(F\), `Embedding` gives a field embedding
\(e\colon\overline F\to\mathbb C\) whose restriction to \(F\) is
continuous. `embedding` constructs one by first embedding the finite
extension \(F/\mathbb R\) in \(\mathbb C\) and then extending through
the algebraic closure. The first map is continuous by finite dimensionality.

For a geometric twisted trace given by \((\rho,A)\), `complexRep` is
the matrix representation \(g\mapsto e(\rho(g_{\overline F}))\) on
rational points. Give the algebraic closure the norm induced by \(e\).
Continuity of scalar extension and of the matrix entries in the canonical
point topologies gives continuity of this matrix map. The complex trace
value is its product with the constant matrix \(e(A)\) followed by trace.
This proves continuity and gives `smooth_read` after pullback by a
continuous homomorphism from the rational points of an affine group
locally of finite type with real Lie group charts. The latter proof uses
automatic smoothness of continuous homomorphisms into the units of a
finite dimensional real algebra, then smooth multiplication and the
continuous real linear trace.

`Coordinates.complexValue` collects the complex trace values into a finite
tuple. Its entries are continuous and their pullbacks as above are smooth.
Injectivity of \(e\) preserves equality of tuples. For a connected
reductive group and an automorphism of finite geometric outer order,
`Coordinates.support` supplies `ArchIntegrals.SupportParameter` for any
union of geometric classes of semisimple representatives. It uses the
Jordan property and the class criterion of `TwistedTraceSupport`.
