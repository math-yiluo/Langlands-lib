# Quotient measures in the split exchange

This is a measure normalization problem derived from the split projection in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, pp. 5–6, (1.0.1)–(1.0.2). It uses the general two-factor exchange of `Langlands.Endoscopy.SplitOrbital`.

Let $G,H$ be second countable locally compact Hausdorff groups and $\tau:H\to G$ a topological group isomorphism carrying Haar measure $\eta$ to $\mu$. For $\delta=(d,e)$ the ambient map is $(x,y)\mapsto(x,x^{-1}d\tau(y))$. The lemma `measurePreserving_ambientChart` proves that this sends $\mu\times\eta$ to $\mu\times\mu$ using the skew product formula. At fixed $x$ the second coordinate is $\tau$ followed by a left translation. The lemma needs only s-finiteness of both measures, left invariance of $\mu$, the matching under $\tau$ and the indicated topological and measurability assumptions.

Write $C$ for the twisted centralizer of $\delta$ and $Z$ for the centralizer of $d\tau(e)$. Assume right invariant Haar measures on both centralizers matched by first projection. Take Borel measurable spaces throughout. Suppose $\nu_C$ on $C\backslash(G\times H)$ and $\nu_Z$ on $Z\backslash G$ satisfy `QuotientIntegration.IsCompatible` for the respective ambient and centralizer measures, with ambient measures $\mu\times\eta$ and $\mu$. This includes the Weil integral formulas and regularity.

`SplitMeasureStatement` asks that the inverse quotient chart carry $\nu_Z\times\mu$ to $\nu_C$. This gives exactly the transport hypothesis in `orbitalIntegral_fibre`. The quotient assertion is stated here without proof. It concerns supplied measures and leaves the integrability of a given orbital integrand separate.
