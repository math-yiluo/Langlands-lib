# Passing exterior freeness through product comparisons

In the opening of §7.8 of *Le lemme fondamental pour les algèbres de
Lie* (printed p. 132), Ngô points out that the Hitchin product formula
of §4.15.1 can supply fibre freeness in place of §7.5.
`StalkProductActionStatement` gives a sufficient cohomological
comparison for this route, including passage to a geometric summand.

Write `H` for the direct sum of ordinary cohomology stalks of a
complex `C` at a point `x`. Let `F` be the coefficient field and
`A = Λ_F V` for finite-dimensional `V`. Suppose given a comparison

$$
H \xrightarrow{s} P \otimes_F E \xrightarrow{p} H,\qquad ps=1.
$$

The factors are finite dimensional over `F`. The action on the product
is on `P` alone, which is free over `A`. Require that `sp` commute with
the operators of all vectors of `V`. Then `H` has a free `A`-module
structure compatible with its scalar action and with both comparison
maps. For a derived retract `B` of `C`, require the projector induced
on `H` to commute with the same generators. The total ordinary stalk
of `B` is also finite dimensional and has a free action compatible
with both induced maps.

In the application `P` represents the abelian factor and the retract
can be a character summand. Producing the split comparison for the
contracted product, identifying its operators with the cap operators
and verifying the projector identities are geometric inputs. The
assertion concerns the total stalk. `SupportFiltration` separately
specifies what is needed to pass from this module to the perverse
support rows.
