# A relative Stokes identity for the exterior pairing

For a coefficient pairing $B$ and a conjugate-linear bracket-preserving map $\sigma$, `CochainFamily.exteriorPair` starts with $B$ on the constant terms and successively applies the two-slot insertion operators of `ZuckermanPairingCalculus` along a list $l$. The recursion inserts the first entry into the first cochain or its conjugate into the second cochain, with the parity sign of the first cochain in the latter case.

The internal condition `IsBracketList` asks that for each pair $X,Y$ in $l$, the bracket $[X,Y]$ lie in the sum of the relative subalgebra and the span of the entries distinct from both $X$ and $Y$. Suppose the first cochain vanishes under insertion from the relative subalgebra and the second under insertion from its image by $\sigma$. If $B(\pi(X)v,w)=-B(v,\pi(\sigma X)w)$, then the resulting pairing satisfies
$$P_l(df,g)+P_l(sf,dg)=0,$$
where $s$ denotes degree parity.

To prove `exteriorPair_stokes`, commute the boundary past successive insertions using Cartan's identity. Commute each Lie derivative so obtained through the remaining insertions. Both operators vanish on the constant-term pairing, by degree and invariance respectively. Every bracket term replaces two entries by their bracket. Insertion from the relative subalgebra can be moved to the front and vanishes by horizontality. Insertion of a remaining entry produces a repetition and hence zero by anticommutation and square-zero. Linearity then handles the entire indicated span.
