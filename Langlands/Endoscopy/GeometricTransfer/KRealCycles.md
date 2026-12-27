# Dual cycle variation in the real relative factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2–3, pp. 32–34, express the relative factor as the ratio of the root products times the inverse of the joint pairing. This module derives a comparison criterion for such expressions. It uses the real Weil group, the Galois group of the algebraic closure of $\mathbb R$, the two-term complexes of `Principal.TorusComplex` and the restriction of pairings from `Weighted.TorusPairingCharacter`. The adjoint maps play the same role as in `SimultaneousTransfer.CycleVariation` over nonarchimedean fields.

`RealCycles.Term.value` is the pairing itself. A `Variation` has a dual cycle $z$ and an equivariant map $j$ from a commutative coefficient group $A$ into the kernel of the differential. It defines a character $\chi$ on locally constant $H^1(\mathbb R,A)$ by evaluating the pairing on the image of a cocycle and $z$.

For new and old terms $r,b$ and a cocycle $c$, `Variation.Relates` asks for two projections of the new Galois complex with adjoint maps in the other direction. Modulo boundaries, the new geometric cycle projects to the old geometric cycle and to $j(c)$. The new dual cycle times the image of $z$ gives the image of the old dual cycle, again up to a boundary. Adjointness, bilinearity and invariance under boundary changes therefore give
$$
 r.\mathrm{value}\,\chi([c])=b.\mathrm{value}.
$$

`Relative` takes a root product at each column and a joint term for comparison with a reference column $o$. The relative factor at $i$ is the ratio of root products at $i,o$ divided by the joint term. When `Realizes` holds, the `prime` ratio of `Transfer.FactorTerms` equals this factor and the `renormalized` ratio equals its reciprocal. With unchanged root ratio, `Relative.factor_change` shows that the new relative factor is the old one times $\chi([c])$ in either convention. The last step uses the exponent-two result of `KRealSigns`.

The complexes, pairings and comparison maps are inputs. These identities do not construct transfer factors or assert the existence of dual variations for an endoscopic family.
