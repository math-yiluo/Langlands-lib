# Genuine characters and functions on the elliptic SL₂ root cover

Take the symmetric orbit cover of `RootCover` and write $p=(z,[x])$ with $x/\bar x=z^2$. Let $\chi$ be a character of $E^\times$ satisfying `IsChi d χ`. In the one-orbit case of Kaletha, *On L-embeddings and double covers of tori over local fields*, §3.2, Definition 3.2.1, pp. 1240–1241, the genuine character is
$$
  \chi_T(p)=\chi(x).
$$
`rootChi` constructs this homomorphism by descent through scalar norms. Its value on `rootSection d z` is $\chi(z)$, and its value on `rootKernel d u` is $\kappa(u)$ by the restriction condition.

`genuineSpace d` is the complex submodule of functions on the cover that transform under scalar translation by $u$ through $\kappa(u)$. `genuineCharacter_iff` checks this property for a homomorphism to complex units by testing it on the kernel alone. The spaces here are algebraic. In particular there are no smoothness or support requirements.

In characteristic zero under `LocalClasses d`, write $x=zu$ with $u\in F^\times$ as in `rootCover_cases`. Then `liftSign` is the homomorphism $p\mapsto\kappa(u)$ from `rootSplit`. It is one on the section and squares to one everywhere. The identity `genuine_eval` reads
$$
 f(p)=f(z,[z])\,\kappa(u).
$$
This proves `genuineEquiv`, the linear equivalence from all functions on $E^1$ to the genuine subspace on the cover. The inverse restricts to the section. The same argument gives `genuineCharacters`, a bijection from ordinary group characters of $E^1$ to genuine group characters of the cover.

Finally, suppose $\chi(x)^2\theta(x/\bar x)=1$ on $E^\times$, the restriction equation of `Chi` for Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75. Since $\theta$ on $E^1$ is then the inverse restriction of $\chi$, `rootChi_comparison` gives
$$
  \chi_T(p)\theta(z)=\kappa(u).
$$
In particular the product is independent of the chosen characters satisfying these hypotheses.
