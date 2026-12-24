# Exactness and faithfulness after change of group

Let `D` identify a connected rational point group with the group acting on
the concrete smooth representations. The functor `D.aubertFunctor` first
pulls back along `D.equiv`, applies rational Aubert duality, and then pulls
back along `D.equiv.symm`.

Pullback along either continuous group isomorphism preserves finite length
and short exact sequences. The lemma `pullback_exact` composes these two
facts with the corresponding conclusions of `RationalAubertExactProof`.
For `pullback_irreducible` the subrepresentations are unchanged by pulling
back along a group isomorphism. Thus preservation of irreducibility by the
middle functor also passes to the composite.

`aubertAction_exact` restricts exactness to the full subcategory of
finite-length objects. The finite-length faithfulness criterion applied to
the composite gives `aubertAction_faithful`. Together these realize the
exactness and faithfulness of the connected functor in the concrete
categories of AGIKMS, Appendix B, §§B.2–3.
