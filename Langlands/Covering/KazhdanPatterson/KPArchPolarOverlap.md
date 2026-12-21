# Opposite charts for the real polar section

The principal section of `KPArchPolarLift` is defined for positive determinant and $L+t>0$, where $L$ is `lengthParam`, $t$ is `realTrace` and $w$ is `realSkew`. Negating the matrix preserves $L$ and reverses $t,w$. On the positive-determinant component, $L^2=t^2+w^2$ and $L>0$. Thus nonzero $w$ puts both $g$ and $-g$ in the principal domain.

`polarUpper` uses the stereographic coordinates of `KPArchPolarChart`, replacing the second real coordinate by its exponential. The formula for `polarBase` gives positive skew, and taking the logarithm of $w/(L+t)$ in the inverse coordinates shows that every positive-determinant matrix with $w>0$ occurs.

For a covering homomorphism $p$ and a principal section $\sigma$, `PolarSection.exists_overlap` finds $z$ over $-I$ such that

$$\sigma(g)=\sigma(-g)z$$

for all positive-determinant $g$ with $w>0$. Choose $z$ so that this equality holds at `polarUpper 0`. Both sides composed with `polarUpper` are continuous lifts of the same map on a connected real vector space. Uniqueness of lifts gives the equality everywhere on that parametrization. Applying the result to $-g$ when $w<0$ reverses the relation.
