# Ordinary classes in a fixed quasi-split Levi

Let \(K/F\) be a separable closure of a nonarchimedean local field and
\(\Gamma=\operatorname{Gal}(K/F)\). Let \(M\) be quasi-split, and suppose
the full Lie centralizer of \(x\in\mathfrak m(F)\) is represented by a
maximal torus \(j:T\hookrightarrow M\). Write \(Y=X_*(T_K)\), and let
\(Q^\vee\subseteq Y\) be the integral coroot span for the geometric root
datum of \((M,T)\).

For each rational class \(c\) in the geometric orbit of \(x\), use the
transporter chosen by `LieClassPoints`. Apply the cup-normalized torus
class map \(d\) to `classInvariant`, the class of
\(\sigma\mapsto g^{-1}\sigma(g)\) in \(H^1(F,T)\). `ordinaryClass` is
the underlying element of \(Y_\Gamma\) of this torsion class. The base
point \(x\) is held fixed. Comparing a different base point requires a
separate normalization argument.

`OrdinaryKernelStatement` asserts that the image of this map is
\[
   (Y_\Gamma)_{\rm tors}\ \cap\
   \operatorname{im}(Q^\vee\longrightarrow Y_\Gamma).
\]
This is a version for the given group of the ordinary labels in
Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §7.1, p. 1811. There the full set of labels
also covers inner forms. The neutral fibre in the present formulation
comes from the kernel of \(H^1(F,T)\to H^1(F,M)\) used in the rational
class decomposition of Halleck-Dubé, §16.1, p. 150. The lattice
description is derived from local duality and the presentation of the
algebraic fundamental group by \(Y/Q^\vee\). Indeed the kernel of
\(Y_\Gamma\to (Y/Q^\vee)_\Gamma\) is the image of \(Q^\vee\) by right
exactness, and the classes of tori land in the torsion subgroup.

## Separation and evaluation

`ordinaryClass_injective` follows from `GeometricLie.weight` by
injectivity of the torus class isomorphism and the inclusion of torsion.
`classWeight_of_lift` computes the coefficient of \(c\) for a fixed dual
point \(\kappa\). If \(y\) maps to `ordinaryClass` in the coinvariants,
the coefficient is \(\kappa(y)\). The proof expands torsion restriction,
substitutes the image of \(y\), and uses the definition of the descended
character. Both lemmas work for any specified class isomorphism \(d\).
