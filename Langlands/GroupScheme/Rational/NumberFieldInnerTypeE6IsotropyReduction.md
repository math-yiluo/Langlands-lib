# Inner E₆ isotropy over totally complex number fields

`NumberFieldTotallyComplexInnerTypeE6IsotropyReductionStatement` deduces isotropy of simply connected absolutely almost-simple inner E₆ over a totally complex number field from trialitarian D₄ isotropy, cyclotomic splitting of torsion torus cocycles, and the outer type A Hasse kernel.

Trialitarian isotropy supplies the last case of isotropy for cubically split E₆. This gives vanishing for prime covers of the inner quasi-split groups. The torus order bound and cyclotomic tower then give vanishing on all finite Galois covers of this class. For an outer quasi-split group, restriction to its quadratic star field uses inner vanishing. The quadratic splitting case and the type A Levi argument, with the outer type A Hasse kernel, descend vanishing to the original cover.

This proves `numberFieldTotallyComplexQuasiSplitTypeE6Vanishing_of_arithmetic` under the three inputs. The inner cubic splitting theorem uses that vanishing to find an actual cyclic cubic extension splitting the given inner group. Cubic splitting isotropy then gives positive split rank over the ground field.

The argument follows Platonov and Rapinchuk, *Algebraic Groups and Number Theory*, §6.6, Theorem 6.26 (printed pp. 352–356), and §6.8, Propositions 6.21–6.22 and Theorem 6.29 (printed pp. 375–382). The cyclotomic argument on printed p. 377 uses Propositions 6.19 and 6.20 from §6.5 (printed pp. 339 and 341). [Chapter 6](https://www.sciencedirect.com/science/article/pii/S0079816908620711)
