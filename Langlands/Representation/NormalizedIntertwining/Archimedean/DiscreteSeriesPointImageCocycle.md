# Reduction of the discrete series image comparison to an ordered source

`ComplexDiscreteSeriesPointOrderedReductionStatement` reduces one image
inclusion for the point assertions of the complex discrete series segment
diagram to the case where the real parts of the fine source exponents
are weakly decreasing. In both source orders, the segment centers satisfy
\(\operatorname{Re}(\mu(s)_i-\mu(s)_j)>-1\) for \(i<j\), and the reversal
and product arrows are given by regular values at \(s\). The source change
preserves the two target induced representations.

Sorting the real parts gives a regular first arrow by strict strip
regularity. The restricted cocycle on discrete series data factors
the arrow from the ordered source through the original arrow, so its
image is contained in the original image. The ordered inclusion then
places the reversal image inside the original image. For the reverse
inclusion, the fine-source strip makes the \(w'\) arrow regular.
`range_le_of_restrictedCocycleAt` then factors the product value through
the segment reversal value. `discreteSeries_segmentImageEq_of_ordered_discrete`
combines the two inclusions for either field where the discrete series
cocycle and strip regularity hold.

Over \(\mathbb C\), `complexDiscreteSeriesRestrictedCocycle` and the complex
inversion half-plane give those two inputs. The ordered case is condition
(*) in Mœglin–Waldspurger, §I.8, printed p. 633. The reduction uses the
cocycle of §I.1(1), printed p. 607, and the forward regular comparison
arrow from the fine-source reordering in §I.11, printed pp. 641–642,
diagram (1). [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
