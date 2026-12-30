# Descent for a condition on families

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.2.1–4.2.3 and
4.3.2, uses the groupoid of Higgs pairs with a given characteristic.
The following general construction isolates the descent argument needed to
impose such a condition on a family. It works for a category-valued
pseudofunctor `F` on the opposite of a category `C`.

A `FamilyCondition F` specifies a predicate on each fibre which persists
under restriction. `P.diagram` has the full subcategory `P.Fiber S` on the
objects satisfying this predicate. Its identity and composition isomorphisms
come from `F`, and coherence follows by applying the faithful forgetful
functor. The fibre inclusions give the strong transformation `P.inclusion`.
If the original fibres are groupoids, the new ones are groupoids as well.

`FamilyCondition.isStack` assumes that `F` is a stack, that the condition
is invariant under isomorphisms and that it can be checked on a covering
sieve. For an indexing family, `forgetData` embeds the descent data fully
faithfully into the ambient descent data, since a compatible family of
arrows lifts without any additional condition. The natural isomorphism
`forgetDataIso` compares the two ways of restricting and forgetting. This
gives full faithfulness of the restricted descent functor when ambient
descent is an equivalence. For essential surjectivity, glue in the ambient
stack. Each restriction of the glued object is isomorphic to the specified
local object, so it satisfies the predicate. Locality now places the glued
object in the full subcategory. Applying this argument to covering sieves
proves descent.
