# Endoscopic transfer on twisted characteristic bases

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.9, printed pp. 18–19, constructs the morphism $\nu:\mathfrak c_H\to\mathfrak c$ from the simultaneous reduction of the two outer torsors to $\rho_\kappa$. Lemma 1.9.1 explains why the common action on the Cartan space induces compatible actions on the two quotients.

For `d : TorsorDatum D G`, `E : d.Associated` specifies the endoscopic outer torsor and its reduction. `TwistedSpace.restrict` reads charts on each of the two bases in a frame of the common torsor `d.P` by applying the respective change of group. `TorsorDatum.transferInclusion` uses `weylInclusion_weight` to view a polynomial fixed by the ambient Weyl group as one fixed by the endoscopic Weyl group on the same character lattice.

Let $S$ be a scheme over a commutative ring $R$, with twisted toral models `A` for the ambient datum and `B` for its endoscopic datum. The predicate `d.IsTransfer E A B ν` requires that in **every** frame of `d.P` over an $S$-scheme the morphism from `B.base.bundle` to `A.base.bundle` is the pullback of `toralTransfer`, induced by the inclusion of invariant rings.

`Langlands.Ngo.TwistedTransferStatement` asserts that over a Noetherian coefficient ring there is exactly one such morphism and that every morphism with this property is finite. This formulation extends the construction to the setting of `ToralTransferStatement` by descent of the split morphism and its finiteness along the common étale frames. Étaleness over the regular semisimple open is a separate assertion.
