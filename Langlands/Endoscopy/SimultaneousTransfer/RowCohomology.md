# Rational classes in one matching row

For a characteristic-zero field $F$, take a [norm datum](GeometricNorm.md) with auxiliary group, and a [matching row](MatchingRows.md) containing a rational point $p$. Assume that the source and endoscopic group are affine over $F$ and that the source is locally of finite type. Write $Z$ for the **full** twisted centralizer of $p$ in a regular model. For any transversal $R$ of the rational conjugacy classes in the row, `NormData.Representatives.classEquiv` gives a bijection

$$
R \simeq \{a\in H^1(F,Z)\mid i_*a=1\text{ in }H^1(F,G)\}.
$$

Here $i$ is the representing inclusion and cohomology uses locally constant cocycles on the absolute Galois group. `RegularModel.ClassKernel` denotes this pointed fiber. This construction supplies cohomological coordinates for the rational classes that index the source in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.4.9, pp. 91–92, formulas (4) and (5). The bijection is derived from Galois descent. It does not identify the endoscopic parameters or give the relative transfer factors.

## Why the whole fiber occurs

`NormData.locus_eq_geometric` identifies the row with the rational points geometrically conjugate to $p$. Uniqueness of the geometric class and [the fiber formula](LeviFibers.md) reduce this to strong regularity of all these points. The defining row condition provides a geometric regular model above the projected target. Compose a transporter from that model to $p$ with one from $p$ to the given point and apply the [descent of regular models](LeviClassDescent.md). In particular there is no connectedness hypothesis on $Z$.

## The class of a transporter

With the right conjugation convention $q=x^{-1}p\alpha(x)$, the graph `RegularModel.RepresentsClass` specifies the cocycle by

$$
i(c_\sigma)=x\sigma(x)^{-1}.
$$

`classEquiv_spec` identifies the image of each representative by this graph. Existence uses [the finite Galois cocycle of a geometric transporter](StableRepresentatives.md) and [finite recovery](../LocalDuality/FiniteRecovery.md) to pass from rational points after base change to locally constant cocycles on geometric points. The displayed equation trivializes the image in the ambient group.

Two transporters $x,y$ for one point have $xy^{-1}=i(s)$, and the second cocycle is $s^{-1}c_\sigma\sigma(s)$. Right multiplication of $x$ by a rational element leaves its cocycle unchanged. Conversely, for cohomologous cocycles the common representative argument in `StableRepresentatives` gives rational conjugacy. These facts give well-definedness and injectivity on the chosen transversal.

For surjectivity, trivialize the image of a representative of $a$ to obtain $x$ satisfying the displayed equation. As its right hand side fixes $p$, the twisted conjugate by $x$ is Galois fixed and descends to a rational point. This point belongs to the row by the geometric description. Passing to its representative preserves the class.
