# Smooth compact averages in mixed matrix coordinates

`translatedAverage` takes a smooth compact test on the infinite adelic general linear group and averages $f(a(k)g b(k))$ over a compact parameter space with finite Borel measure. Both multipliers need only be continuous in the parameter.

In the global units chart, the translation is a real linear transformation on matrices depending continuously on $k$. It takes the open set of units into itself. The test has a smooth coordinate expression there by `coordinateExtension_contDiffOn`, so `compactLinearParameterIntegral` gives smoothness of the integral on this same open set. Restricting along the smooth units inclusion recovers the required manifold smoothness. The support lies in the product of the inverse left image, the original closed support and the inverse right image, a compact set.

In rank two `biTest` applies this construction twice with the normalized compact law of a chosen place. Its value agrees with `biAverage` by evaluation of the two translations.
