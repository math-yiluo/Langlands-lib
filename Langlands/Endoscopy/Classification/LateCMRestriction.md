# Restriction of characters in a quadratic local extension

`LateCMRestrictionStatement` computes the lower-field restriction of a character using squares of elements outside the upper Weil group. This is a local step for the line constituents in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, Proposition 8.3.1(ii)(b), p. 237. It also applies to ramified quadratic extensions of p-adic fields.

Let $H$ be the image of $W_E$ in $W_F$. For $x$ outside $H$, the element of $W_E$ above $x^2$ has geometric reciprocity value equal to the image of the reciprocity value of $x$ under field inclusion. Thus a multiplicative character of $E^\times$ takes the constant value $s$ on these upper values exactly when its restriction, pulled back to $W_F$, is trivial on $H$ and equals $s$ off $H$.

This is a derived transfer calculation. The two cosets form one orbit under an outside element, so the group transfer reduces to its square in the upper abelianization. The geometric transfer square of `ExtensionWeilTransferReciprocityStatement` then gives the field inclusion. No global existence statement is made here.
