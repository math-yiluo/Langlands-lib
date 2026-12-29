# Admissible traces on a fixed source height class

Arthur, *A stable trace formula III*, §5, proof of Lemma 5.1, fixes a class $X_v$ in the quotient of the local height lattices on p. 63. The equivariance of the spectral transform under twists on p. 65 precedes (5.1). This module gives the corresponding identities for traces of admissible representations on nonarchimedean source tests, evaluated on a single height slice.

## The height character

Let $X$ be a `SourceSpace` with identity twist, $C$ a `SourceCentre` with period group $Z$ and character $\zeta$, and $D$ the ordinary valuation height on $G=X.G(F)$. Write $Q$ for `SourceHeightQuotient C`, the quotient of the valuation lattice by the heights of the period group viewed inside the full centre. `sourceHeightProjection_spec` proves that this projection has exactly the fibres modulo $D(Z)$ computed in the ambient group. Indeed a period is a central point and conversely the inverse image of $Z$ in the full centre consists of those same periods.

`sourceHeightCharacter` pulls any character $\chi:Q\to\mathbb C^\times$ back along the height class map to give $\psi$ on $G$. The ordinary chart has zero origin. The map $\psi$ kills $Z$ and is unramified in the sense that it kills every compact subgroup $K$. To see the latter, restrict $D$ to $K$ and use `zero_on_compact_height_kernel` with the identically zero chart on $K$. Its kernel is compact, and the valuation lattice is torsion-free. Thus $\psi$ has open kernel. Twisting an admissible representation by $\psi$ preserves admissibility and preserves the prescribed action of $Z$.

## The trace formula on a slice

Fix $q\in Q$. For $f$ in `C.compactTests`, `sourceClassSlice` is the compact test obtained by changing to valuation coordinates and taking the height slice at a chosen lift of $q$. `sourceHeightTrace` evaluates `Character.distribution` of an admissible representation $\pi$ on this test with the source Haar measure. When $Z$ acts by $\zeta$, `sourceHeightTrace_lift` proves that any lift gives the same result. It uses `slice_eq_of_projection`, since the equivariance on the test and the character distribution cancel in a change of lift.

For a central element $k$ of valuation zero, slicing commutes with pullback by $x\mapsto kx$. This is left translation by $k^{-1}$ in the convention of the integrated action. If $\pi(k^{-1})$ acts by $c$, `sourceHeightTrace_pull` therefore gives $c$ times the original trace, by linearity of the finite-rank trace.

On the chosen slice, multiplication by $\psi$ is multiplication by $\chi(q)$. Applying `twistedDistribution_twist_eq_comp` with the identity endomorphism gives `sourceHeightTrace_twist`,
\[
  \operatorname{Tr}_{q}(\pi\otimes\psi,f)=\chi(q)\operatorname{Tr}_{q}(\pi,f).
\]
The scalar becomes $e^{\lambda_v(X_v)}$ for a character with this exponential value at $q=X_v$. The identity is for the slice trace. It does not supply a spectral basis or coefficients for (5.1).
