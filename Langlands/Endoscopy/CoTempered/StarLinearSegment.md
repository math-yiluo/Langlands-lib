# A segment head on the embedded Levi

Let $S$ be a strong head of the increasing segment induction attached to $\Delta$ over a p-adic field with the supplied topology. Write $r$ for the cuspidal rank, $l$ for the length and $n=lr$. `StarLinearSegmentStatement` gives the following two conclusions.

* For $0<k<n$ with $r\nmid k$, the ordinary coinvariants of $S$ under the standard radical of shape $(n-k,k)$ are zero.
* For $0<q<l$, take the actual embedded Levi with blocks of sizes $(l-q)r,qr$. The Jacquet module normalized by the Haar modulus is equivalent to the external tensor of heads of the terminal and initial segments, respectively. The action uses `StarLinearSegment.coordinates`, which reads the two block matrices in this order.

This is the embedded-Levi form of `Langlands.Classification.SegmentHeadJacquetFormula`, the two-block formula of Zelevinsky, Proposition 9.5. It supplies the linear calculation used in the segment support argument for AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. The classical group orbits are separate from this GL statement.
