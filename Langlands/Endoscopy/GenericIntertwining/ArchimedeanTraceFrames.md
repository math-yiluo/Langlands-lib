# Complex trace planes in a real radical

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §§1.1–1.2 and §2.7 (pp. 56, 60) use the trace character on a quadratic extension and the product pairing on its trace-zero line. For $E/F=\mathbb C/\mathbb R$, the measure decomposition in §2.7 gives a fixed factor $|2|_E^{1/2}=2$ per complex parameter relative to ordinary real and imaginary coordinates. On $E_0=i\mathbb R$, the pairing $\beta(it,is)=-ts$ has absolute determinant one in this coordinate.

## Construction

Take a fine real frame `B` in raw coordinates. Mark the weights carrying complex trace coordinates by a Boolean function `J`. This marking is an input on the fine spaces, before any change to a smaller split part. It should be constant on opposite weights. In particular, if a fine weight space is a complex plane, both its real axes have the same mark. `traceFrame` multiplies each marked vector by $1/\sqrt{2}$. The basis measure of the resulting smaller parallelepiped is one, so its density in the old coordinates increases. For a Cartan-paired frame such as `A.paired`, `cartanPaired_traceFrame` proves compatibility with the opposite chart. Indeed, independence of the weight spaces forces the Cartan mate to have the opposite weight and hence the same rescaling.

For a split inclusion `hs`, use `(B.traceFrame J).coarsen hs` in `RootBases.rootVolume` or `RootBases.quotient`. The frame is fixed for all target lifts. Thus the common-source product theorem applies for any nonzero scale and length-additive pair. `fineIndex` recovers the original fine weight of a transported inversion vector, and `traceCount` counts the marked real directions selected by the quotient.

## Density

The proof of `traceFrame_rootVolume` applies `mem_coarsen_inversionBasis` to show that the inversion frame is the independently rescaled old one up to a permutation. `CoordinateHaar.factor_of_units` then computes its density as $(\sqrt{2})^{\mathrm{traceCount}}$. The result holds before and after any uniform change of scale. For a real character with parameter $a\ne0$, inversion dimension $d$ and $2m$ marked directions, `mixed_rootVolume` gives

$$ 2^m (\sqrt{|a|})^d $$

relative to the unscaled raw frame. `unitary_rootVolume` gives $(2|a|)\sqrt{|a|}$ for $d=3$ and two marked axes, matching the field factors of the $E\times E_0$ chart in §2.7. The theorem takes these dimension and marking counts as hypotheses. Identifying particular matrix coordinates with the fine frame is separate from this density computation.
