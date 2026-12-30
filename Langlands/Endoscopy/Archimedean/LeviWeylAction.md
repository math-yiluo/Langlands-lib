# The action on the Levi product

In MW IV.1.4, p. 433, the Weyl group of the twisted minimal Levi acts on the direct sum of the elliptic Paley–Wiener spaces. The sum for finitely many Levis is written as a product. `LeviWeylActionStatement` constructs the continuous linear action from transport data in the normalized sections. This step works for arbitrary groups and products, without a finiteness assumption.

## Transport hypotheses

`LeviTraceData.WeylTransport` gives a representative $g_s$ for pullback, corresponding to the **inverse** Weyl element in the geometric application. The identity is represented in every Levi, and $g_{sr}$ and $g_rg_s$ agree up to left multiplication by the final Levi. The moves $a\mapsto b$ of Levi indices and the complex linear isometries $u_{s,a}$ on the split parameters satisfy the identity and product laws together on the disjoint union of split duals. The isometries preserve the norm of the real part. The element $g_s$ carries the full Levi subgroup at $a$ onto that at $b$. Each section index $i$ admits a comparison `Takes` to some index $j$ with phase $c$, and every such comparison preserves the index size.

These are hypotheses on the coordinate system. Identifying the group with the geometric Weyl group, constructing the isometries from compatible heights and verifying existence and size preservation of comparisons for the geometric data are separate issues. See MW IV.1.1, pp. 425–427, for the geometric choice of heights.

## Result

The unique action by complex linear homeomorphisms satisfies, for every comparison and complex parameter $t$,
\[
  (\rho(s)f)_{a,i}(t)=c f_{b,j}(u_{s,a}t).
\]
Here the phase occurs with the sign prescribed by the circle covariance of IV.1.4 (2). A family is fixed exactly when this equality with $f$ in place of $\rho(s)f$ on the left holds on all imaginary axes. For any assignment of ambient labels unchanged under the comparisons, each group element satisfies `PW.Levi.PreservesTypes`. Continuity concerns each linear operator on the product with its Paley–Wiener topologies.
