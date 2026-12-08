# Tame quotient actions on integral normal level covers

For a normal refinement \(V\subseteq U\) of small tame levels, the fixed hyperspecial factor at \(p\) cancels from the quotient of product levels. The map `cmTameResidualEquiv` realizes this cancellation by inserting each tame representative with identity \(p\)-component. Injectivity follows by testing membership of its image in the fine product level. For surjectivity, a full representative and the insertion of its tame component differ by an element of the common hyperspecial group.

The action `cmIntegralTraitTameTorsor` uses this equivalence on the represented finite étale cover supplied by `cmIntegralTraitNormalTorsor`. Its finite geometric torsor property follows by transfer of the unique deck element through the equivalence. The representative formula follows by checking the inverse translation on the generic fibre and extending the equality to the smooth model by dominance.
