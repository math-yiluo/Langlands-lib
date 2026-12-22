# Real K-space orbital quotient

The real K-space of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.1.11, is a finite collection of rational charts. `KOrbital.Data K` assigns to each twist in `MW.KSpace` its real Lie charts, source character, measures and the convergence hypothesis for regular orbital integrals. The component measures include those for the neutral centralizers with the comparison to full centralizers. This construction uses a fixed measure coordinate. It does not impose compatibility between those choices on different components or construct the common Weil class.

`invariant C` uses the product of the smooth compactly supported test spaces and the disjoint union of the sets of regular indices. `value` identifies evaluation on `K.points` with evaluation of the corresponding test. `regularEquiv` identifies the indices with the strongly regular K-points by regrouping the component tag, point and regularity proof.

With the normalization of I.2.3–4, `eval_proj` gives the integral at a tagged point as the product of the square root of the absolute moving discriminant, the rational centralizer index and the full-centralizer integral with the component character. This follows by unfolding `ArchIntegrals.source` on the indicated component.

`I C` is the quotient by the common kernel of those orbital integrals. Applying `ArchOrbital.Family.equiv` gives the continuous linear equivalence `equiv C` to the product of component quotients. `equiv_proj` and `eval` describe projection and evaluation under this equivalence.
