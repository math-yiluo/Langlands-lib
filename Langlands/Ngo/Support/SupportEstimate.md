# From the support piece to the weak estimate

This is a conditional reduction in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.2–7.4, pp. 114–116 and 121. It takes place on the geometric base. Let $C$ be a bounded constructible complex, indexed as the **unshifted** direct image or one of its character summands. For $Z$ of dimension $z$ in a base of dimension $s$, `supportOccurrences` records degrees $n$ with a simple quotient of a subobject of ${}^pH^n C$ of closed support exactly $Z$. The same $C$ is used throughout.

`SupportEstimateStatement` uses the following inputs.

* `GeometricFactorSplitting` realizes each such simple constituent $T$ as a summand $T[-n]$ of $C$. This is the part of purity and geometric decomposition needed here.
* `SectorSymmetry` gives geometric isomorphisms between the perverse degrees reflected about $s+d$. For a character summand this requires symmetry within that summand. Duality interchanging characters does not suffice.
* `OrdinaryCeiling` gives vanishing of $H^j C$ for $j>2d$.
* `GenericSupportForm` identifies the restriction of $H^{-z}T$ on an ambient open with a nonzero lisse sheaf pushed forward from the closed support there. `LocalSupportSheaf` records the closed immersion by its range, the actual module pushforward and the nonzero geometric fibres.
* `FreeSupportAction` gives perverse summands $B_n$ of ${}^pH^n C$, each nonzero exactly when it has a simple constituent with support $Z$. At a point of $Z$, their ordinary degree $-z$ fibres identify with generating graded pieces of a nonzero free exterior module. Its generator space has dimension $2(d-\delta)$ with truncated natural subtraction, and each generator lowers the degree by one. This is the portion of §7.4.10 needed for the estimate. In the application $\delta$ is the minimum affine dimension on $Z$ and the generators come from the Tate space of the abelian quotient. Freeness of the entire cohomology of a single fibre alone would not provide this input.

With the dimension formula $\operatorname{codim} Z+z=s$ and nonempty occurrence set, the conclusions are the integer amplitude bound $2(d-\delta)$, the inequality $\operatorname{codim} Z\le\delta$ and, in case of equality, `LocalSupportFactor` for $H^{2d}C$. The last condition uses an actual retract after restriction to an open meeting $Z$. The local system may differ from the original constituent's local system. No global regularity, arithmetic splitting or descent is asserted.
