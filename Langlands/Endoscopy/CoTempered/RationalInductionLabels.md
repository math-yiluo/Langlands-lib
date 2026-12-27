# Opposite induction of the specified Levi dual

`leviGroup K M` views the inducing group $M$ as a local group with
identity subgroup $M\cap K$, the Borel measurable structure and Haar measure
`Measure.haar`. The two constructions below are internal applications of
the rational comparison to the local representation models of the Library.
They use the two parabolic cases of AGIKMS, §§6.1 and 6.3 and Appendix B.3,
with the character convention of Appendix B.4–B.5.

Write $R$ for the parabolic with standard connected chart and $Q$ for its
opposite. Let $D_G$ be the assembled signed terminal action and let $\chi_Z$
be the correction character for the ambient center ranks. In each case the
source coefficient is the representative of an admissible irreducible
label $\pi$ of the full inducing group.

* When $M\le K$, `insideLabel` gives
  $D_G(i_R\pi)\simeq\chi_Z\otimes i_Q(\pi^\sharp)$. The local group on
  $M$ is connected. The rational packet comparison `packetModelIso`
  identifies the coefficient dual with the model of the packet dual label.
  `assembledCenterInside` applies the comparison on the two supports and
  absorbs the character on the target.
* When $\varepsilon\in M$, `matchedLabel` gives
  $D_G(i_Q\pi)\simeq\chi_Z\otimes i_R(\pi^\sharp)$. Here the input is
  an `ExtensionSystem` for the matched Levi family with center ranks
  `Z.levi C.action.a P.exterior` and the indicated root reindexing.
  `extensionLabel` identifies the full Levi dual with the corrected sharp
  representation, including the outside action. `matchedCenter` transfers
  the correction. Finally `DualImages.assignedEquiv` identifies the sharp
  representation with the chosen representative of `I.models.dual π`,
  and normalized induction carries this isomorphism to the target.
  The argument allows reducible restriction to $M\cap K$.

Irreducibility supplies the finite-length input in both cases. The results
are `AssembledComparison` objects, so they also specify the comparison used
for maps and summands.
