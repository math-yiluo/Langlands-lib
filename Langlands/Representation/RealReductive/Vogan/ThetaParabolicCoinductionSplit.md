# A central splitting of coinduction

`thetaParabolicCoinductionSplit` applies `CoinductionCenterLowers` to the two coinduction adjunctions for an inclusion of parabolic modules. It gives the splitting before passage to the derived Zuckerman functor in the translation argument of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, pp. 631–633.

Let $i:W_0\hookrightarrow W$ have coinduced modules $C_0,C$ with counits $\varepsilon_0,\varepsilon$. Assume inner type and a scalar ambient character $\chi$ on $C_0$. Suppose a central element $z$ with $\chi(z)=1$ takes every parabolic Lie map into $W$ into the range of $i$ by precomposition. Then there are intertwiners $j:C_0\to C$ and $q:C\to C_0$ with
$$
\varepsilon j=i\varepsilon_0,\qquad qj=1,\qquad jq=z|_C.
$$

Adjunction gives $j$. For $q$, apply the hypothesis to the counit $\varepsilon$. The action of $z$ intertwines both actions by inner type, so the unique factorization of $\varepsilon z$ through $i$ intertwines the parabolic actions. Its adjoint is $q$. Uniqueness gives $jq=z|_C$. The central action fixes the image of $j$ because $\chi(z)=1$. Applying uniqueness at $C_0$ and cancelling $i$ now gives $qj=1$.
