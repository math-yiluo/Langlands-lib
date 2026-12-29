# From local integrals to a finite sum

`sum_patches` applies the localization argument of `StationaryShift` together with a local evaluation of the form obtained in `StationaryLocal`. The hypothesis on separation says that, in any open neighborhood of the finite set of centres, one can capture all points with $\|\delta v\|^2\le\sigma\|v\|$ for some $\sigma>0$.

First choose a strict upper bound $K$ for the norms of the finitely many centres in the orbit variable. Around each centre take points of norm less than $K$ strictly closer to it than to every other centre. The resulting neighborhoods are disjoint. Shrink them to the domains of the local evaluations. Separation for their union gives the boundedness hypothesis in `localize_gradient`.

Choose $C$ large enough for all the local identities and for localization. Then take $r$ small enough for all the identities at this $C$ and for $r\|\delta\|<\sigma$. The relation $\|a\|r^2=C$ is possible for all sufficiently large frequencies. On the gradient cutoff the bound $\|\delta v\|^2\le r\|\delta\|\|v\|$ places every point in the union. The radial amplitude is one there by the bound $K$. Finite additivity now gives the result, including a zero integral for an empty family of centres.
