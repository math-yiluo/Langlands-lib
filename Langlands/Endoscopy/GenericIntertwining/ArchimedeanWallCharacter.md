# The character scale of the Arthur multipliers

In AGIKMS §1.2 the Haar convention uses the self-dual volume of the additive character. For the scalar of Appendix A.6 we can isolate its dependence on that character even before proving the unnormalized Plancherel identity. `WallSpectrum.standard` replaces each additive character parameter $a$ and epsilon measure parameter $c$ by $1$, leaving all graded Weil representations unchanged.

Write $r$ for `WallSpectrum.volumeRatio`. For real data of total dimension $d$, it is $\sqrt{|a|}^{\,d}$, counting a two-dimensional induced representation twice. For complex data of dimension $m$ it is $\|a\|^m$. In complex trace coordinates the absolute measure scales are $2\|a\|$ and $2$ per coordinate, so the ratio omits the factor $2$. For general lists the definition multiplies ratios over the terms, with no extra power from the grade. These formulas compare the scalar factors for the specified volume scales. They do not determine the bases of the root spaces.

`WallBlock.arthur_standard` follows from the explicit epsilon quotients in `ArchimedeanWallScalar`, using $\sqrt{x}\, x^{-1/2}=1$ for $x>0$. The density calculation uses `ArchimedeanWallDensity` and squares the volume ratio. Both are pointwise identities using the same totalized divisions on each side. Taking list products gives `forward_standard` and `density_standard`. The ratio is positive and unchanged by duality, so `backward_standard` follows by dualizing and negating the variable. In particular, if $D$ is the given spectrum and $D_0$ its standardization, then

$$
r A_D(z)=A_{D_0}(z),\qquad r B_D(z)=B_{D_0}(z),\qquad
\operatorname{density}_D(z)^{-1}=r^2\operatorname{density}_{D_0}(z)^{-1}.
$$

Here $A,B$ denote scalar multipliers. The last equality is `density_inv`, in the direction needed when the two unnormalized integrals are each multiplied by $r$.
