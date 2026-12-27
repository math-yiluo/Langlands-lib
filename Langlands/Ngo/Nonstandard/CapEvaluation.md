# Computing the action of a lifted class on germs

Let $c:H\otimes A\to A$ be a morphism of bounded constructible complexes
over a scheme with Noetherian underlying space and take a lift
$a:\mathbf{1}[1]\to H$. The degree-lowering construction in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§7.4.6–7.4.9, calls for
matching the action of the class at a point with a morphism of complexes.
Here the lift is given. No strict local assumption is needed to compute
its action.

For every geometric stalk at $x$, `derivedCap.capClassValue_of` proves
that `derivedCap c x` evaluated at `capClassValue` of $a$ sends the
summand in degree $m$ to the summand in degree $m-1$ by the stalk map
of `capGenerator` followed by `capStalkShift`. This compares the action
constructed from pairings on germs with the ordinary cohomology map of
the generator on the full direct sum, one summand at a time.

The section calculation works for any module map $b$ out of the regular
module. `capSections.regularSection` is the presheaf map out of the
unit obtained by evaluating $b$ on the ring unit. Inserting this section
in a pairing agrees on each neighbourhood with applying the underlying
map of modules after insertion of $b$. The proof uses the action
description of the relative left unitor, the unit law for the module
and lax monoidality of the inclusion of sheaves into presheaves.
Naturality reduces the general insertion to that calculation.

The germ of this section at any lift of the point is its germ on the
terminal neighbourhood by restriction. Represent the other stalk
element by a local section and use `derivedCap.computes` on this common
neighbourhood. Naturality of germs and `derivedCap.classMap_stalk` then
give the asserted formula.
