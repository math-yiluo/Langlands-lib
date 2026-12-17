# Recovering the local multiplier

This internal reduction connects [the compact Fourier comparison](CompactExtremalRestriction.md) and [the phase computation](CompactExtremalPhase.md) to the two distributions of [LocalFormPair](LocalFormProduct.md). In the direction used in AGIKMS, Appendix E.3, take a proportionality $P.\mathrm{twisted}=c\,P.\mathrm{stable}$ on the available tests. Here $c$ can be any complex number. No proportionality theorem is proved or assumed in the analytic inputs.

## From tests to the regular chart

`ChartLimits P χ S` means that at each unitary tuple with distinct squares there is one sequence of available tests on which the two values tend respectively to $\chi(z)$ and $S(z)$. In the intended application the tests localize at $\delta=kJ^{-1}$ with $k$ of spectrum $z$. Both limits use the same Haar normalization. In particular $S$ refers to the density **after** pulling back the stable distribution by transfer and changing measures to the twisted side. Existence of these tests and both density calculations are inputs. By uniqueness of limits on this sequence `ChartLimits.proportional` gives $\chi(z)=c S(z)$ with the original multiplier, even if the available space is smaller than the usual smooth test space. There is no limiting argument at a wall.

## Extracting and cancelling

Write $r=(n-1,\ldots,0)$ and $A_v=\det(z_i^{v_j})$. The separate geometric input is

$$S(z)=b(m)(\prod_i z_i)^{n-1} A_m(z)/A_{2r}(z),\qquad b(m)=(-i)^{\sum_i(n-1-2i)m_i}.$$

The spectral inputs are the regular restriction of the compact expansion with multiplicity traces $a$, the growth and dominance bounds, and $a_m=\prod_{i<j} G(m_i-m_j)/C(m_i-m_j)$ from the extremal line. In particular these two formulas can be studied without a relation between the forms. The three distributional and polynomial targets `SeriesStatement`, `WallExtensionStatement`, `PolynomialStatement` are explicit additional hypotheses. They let `compareCoefficients` apply to the regular identity with multiplier $c b(m)$.

For gaps greater than `gap n (clearingPower n)`, [the finite calculation](CompactExtremalCoefficient.md) evaluates the cleared coefficients at $m+r$. Thus `normalize` obtains $a_m=c b(m)\cdot1$. The independent phase comparison gives $a_m=b(m)\ne0$, hence $c=1$. Substitution gives equality on **all** available tests. If the stable form vanished there, zero would also be a multiplier. Applying the same uniqueness argument to zero gives a contradiction, so `Normalized` also supplies `P.HasNonzeroTest`.

`normalize_mixed` treats the two singleton blocks with $m_0-m_1=2k+1$, $k\ge12$. It returns the normalization together with the signed value $a_m=(-1)^k(-i)$ and $b(m)^2=-1$. These results require neither another auxiliary weight nor a comparison over a second field.
