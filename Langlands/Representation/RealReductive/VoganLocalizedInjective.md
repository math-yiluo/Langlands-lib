# Injective pair modules with an invertible weight operator

For a weight denominator $Y$ and a vector space $E$, `fractionCofree`
represents linear maps from the localization of a module to $E$. The
construction uses `wordSpace` with output in sequences in $E$. Compatibility
requires $f(Yx)_{n+1}=f(x)_n$, which is the relation for evaluating a linear
map at the fractions $Y^{-n}x$. Evaluation satisfies this relation on the
word space by checking its generators. Every compatible map lifts to an
intertwiner, and evaluation determines that intertwiner uniquely.

An injection of pair modules induces an injection of the localized spaces
by `VectorLocalization.map_injective`. Split this last injection linearly,
extend the map to $E$, and lift again. This proves injectivity of the
representing module in the category of pair modules. Finally, evaluate its
own fractions after successive inverse shifts. The resulting compatible
sequence gives a retraction from the localization onto the representing
module. Hence $Y$ acts bijectively there as well.
