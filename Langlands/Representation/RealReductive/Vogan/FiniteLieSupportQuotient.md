# Realizing finite-dimensional central support on quotients

`finiteLieSupportQuotient` concerns a finite-dimensional complex representation of the complexified Lie algebra of a real reductive group. If an algebra character $χ$ of the enveloping center vanishes on the central annihilator, there is a nonzero finite-dimensional Lie quotient with infinitesimal character $χ$. The representation need carry no compact group action.

The proof refines `finiteLieCharacterQuotient`, which supplies a quotient with some scalar character. Choose a central element $z$ with $χ(z)\ne 0$ of minimal operator rank among such elements. Its image $U$ is a Lie submodule and is nonzero by the annihilator hypothesis. Apply `finiteLieCharacterQuotient` to $U$ and write $q$ for the quotient map and $ψ$ for the resulting character.

For $a$ in the kernel of $ψ$, suppose $χ(a)\ne 0$. The image of $za$ lies in $U$ and has dimension at least that of $U$ by minimality, so it equals $U$. Yet $q$ kills this image because the composite of $z$ with $q$ intertwines and $a$ acts by zero on the quotient. This contradicts nonzero surjectivity. Therefore $\ker ψ\subseteq\ker χ$. Subtracting the scalar $ψ(a)$ from an arbitrary central element $a$ gives equality of characters. The composite $q\circ z$ realizes the required quotient.
