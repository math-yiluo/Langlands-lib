# Stable support meeting the good open

This is a geometric reduction of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Theorem 7.8.3, pp. 132–133. `StableSupportMeetingStatement` has conclusion `Langlands.Ngo.Nonstandard.FullSupportMeeting j P`, the condition used to control restriction to the good open. It is conditional on the realization of the relevant objects and geometric inputs.

Take the geometric pointed anisotropic base for $S$, its good open for $j$, the unshifted geometric direct image for $A$, and its stable summand for $B$. Use the trivial character of the finite quotient acting on the specified perverse and top ordinary cohomology. Take $P$ to be the stable perverse piece in degree $n$ and $Y$ the stable ordinary sheaf in degree $2d$. The constancy assertion of §6.5.1 supplies more than the local freeness required of $Y$ here.

`GoodDefectBound` asks for each point of the open to have a defect value bounded by its coheight in the ambient base. With $D$ given by the defect strata, this follows from their codimension bounds on the good locus. `SupportGeometryMeeting` requests the inputs at the minimum only for the closed supports of simple subquotients meeting this open. Nothing is required of supports disjoint from it.

As in `SameCharacterSupport`, one must supply the character realization, geometric splitting, symmetry and ordinary ceiling. The free action needed in `SupportGeometryAt` concerns a support summand. In the Hitchin case Ngô explains on p. 132 that the product formula of §4.15.1 can supply the fibre calculation of §7.5. Passing to the support summand still needs the arguments of §§7.6–7.7. This statement neither asserts an arithmetic decomposition nor assumes the global codimension conjecture of §7.8.1.
