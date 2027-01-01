# Compact central directions in tempered presentations

Suppose $\pi$ has a presentation `IsPresentation π P δ ν` and `C : Constituent P δ` has compact Cartan $\mathfrak t$ and Harish-Chandra parameter $\lambda$. Take $X$ in the compact Lie algebra of the ambient real reductive group and assume $X$ commutes with every element of the ambient associative algebra. `centralCartanLift` gives its lift $Y\in\mathfrak t$ with the same underlying algebra element. Then `presentation_central` shows for every vector $v$ that
\[
 \pi(\exp X)v=\exp(\lambda(Y))v.
\]
This calculation applies to the compact scalar directions of real unitary groups in the analysis of the same-Levi integral of AGIKMS, arXiv:2410.13504v3, Appendix A.6, p. 151. It is an internal consequence of the presentation and the central action formulas in the real reductive group theory.

The split directions are self-adjoint and $X$ is skew-adjoint, so the trace form pairs them to zero. Together with commutation this puts $X$ in the Lie algebra of the zero Levi, unchanged on passing to the identity component. Its bracket with the Cartan vanishes, hence it belongs to the Cartan by self-normalization. Conjugation fixes $X$, so its exponential is central. On the Lie algebra center every root vanishes by `root_apply_eq_zero_of_mem_center`. Thus every root half-sum in the character formulas evaluates to zero on $Y$.

For a limit of discrete series use `IsLimitOfDiscreteSeries.hasCartanCentralAction` with the positive system from the constituent. For a discrete series use `discreteSeriesParameterCentreAction` and its character differential. In each case the scalar is $\exp(\lambda(Y))$ on the constituent. Pick a nonzero vector in it. Irreducibility of $\delta$ from the basic data extends the scalar identity to the whole space by `eq_smul_one_of_isTopologicallyIrreducible`.

The exponential of $Y$ in the identity component has image $\exp X$ in the ambient group by the formula for `toUnits_exp`. In the smooth induced picture, left translation by this element evaluates a section at $x(\exp X)^{-1}$ by centrality. The covariance at split coordinate zero gives exactly the action of $\delta$ at the original element. Equality extends to the Hilbert completion by `ext_of_normalizedInductionEmbed` and transports through the isometry in the presentation.
