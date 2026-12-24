# Pinned coordinates and the diagonal of the twisted splitting formula

`SplittingFormulaStatement` identifies the ambient image of a splitting path value with the corrected Tits representative between the two frame elements. The Weyl label and the value depend on the Galois element only through the translated endpoint. For a path from a frame to itself the inversion product agrees with `TransferFactor.splittingTorusPart`.

## Formula

Use [splitting frames and paths](SplittingPath.md) over an extension $K/F$ with $K$ infinite. For a path $P$ from $X$ to $Y$ over $\sigma$ write $w=P.w$, and write $\beta_{X,j}$ for the root transported by $e_X$. Then
$$
\sigma\beta_{Y,j}=\beta_{X,w\sigma j},\qquad
i(P.\mathrm{value})=h_X\,\mathrm{corrected}(A_X,w)\,\sigma(h_Y)^{-1},\qquad
A_X(j)=a(\beta_{X,j}).
$$
Here $\sigma j$ denotes the pinned Galois action and `Splitting.corrected` multiplies the canonical representative $n(w)$ on the left by the product of the pinned coroots at $A_X(j)$ over $j>0$ with $w^{-1}j<0$. For fixed frames, equality of $\sigma(h_Y)$ and $\tau(h_Y)$ suffices for equality of labels and values of any two paths over these elements.

If $Y=X$, the pinned Galois action preserves positivity. Thus $w^{-1}j<0$ is equivalent to negativity of $\sigma^{-1}\beta_{X,j}$ in the transported positive system. This identifies the factor $P.x$ with the ordinary torus part used in the splitting cocycle.

## Origin

The diagonal comparison unpacks the normalizer and inversion terms in the splitting invariant. The version with different frames combines the Galois formula with the change of Borel in the same construction. It prepares the multiplication of paths and comparison by a fixed coboundary.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5, formulas (2.1.3)–(2.1.5), Lemma 2.2.2 and Proposition 2.2.3.
