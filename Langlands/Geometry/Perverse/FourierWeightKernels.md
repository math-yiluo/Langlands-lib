# Changing variables in a Fourier weight test

The lemmas here separate the two base changes needed to apply Fourier inversion on a fiber. All compactly supported cohomology is taken as a Weil complex on the base point.

`compactComp` compares integration over a scheme with integration in two stages. `reflectFinitePush` specializes finite weight detection to pushforward with compact supports, using properness.

For a cartesian square with bottom map $r:U\to X$ and right map $q:Y\to X$, write $a:V\to Y$ and $b:V\to U$ for the two projections. `compactPullTensor` transfers an upper bound on the compactly supported cohomology of $b^*G\otimes a^*K$ to the cohomology of $G\otimes r^*q_!K$, for $G$ lisse. This follows by integrating first along $b$, applying the projection formula and then using compact-support base change.

`fourierAt` takes $U$ to be the pullback of the affine plane over a finite scheme $T$ mapping to the frequency line. A bound $w$ on the compactly supported cohomology over $U$ of the restricted Fourier integrand gives a bound $w+1$ on the transform restricted to $T$. Integration along $U\to T$ followed by finite weight detection on $T$ gives the bound before shifting. Pullback commutes with tensoring by the lisse kernel. Base change and the defining shift by one finish the comparison.
