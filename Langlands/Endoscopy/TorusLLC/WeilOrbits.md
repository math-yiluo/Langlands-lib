# Orbit sums in a Weil module

Let $B=A\oplus I_G$ be the integral representation of `WeilModule` for a
`WeilPresentation` with quotient $\pi:W\to G$ and crossed homomorphism $u$.
For a subgroup $H$ of the finite group $G$, write $V=\pi^{-1}(H)$.
The composite of $u$ and the projection `coin` to $B_H$ restricts to an
additive homomorphism $V\to B_H$, called `coinAbove`. This follows from
the crossed identity since $H$ acts trivially on coinvariants.

The theorem `norm_bijective` gives a criterion for the actual norm
$B_H\to B^H$ to be bijective. It suffices that every fixed $(a,0)$ is
$N_H u(w)$ for some $w\in V$, and that $N_H u(w)=0$ for $w\in V$ implies
$[u(w)]=0$ in $B_H$. The criterion reduces the computation to the
subgroup on which transfer is defined.

For injectivity, `coin_exists` shows that if the augmentation coordinate
of $N_H b$ vanishes, then the class of $b$ is represented by $u(w)$ for
some $w\in V$. Pass to the quotient of $B_H$ by the image of `coinAbove`.
By `u_decompose` only the sum of section terms remains. The image of
$u(s(g))$ in this quotient is constant on $Hg$, by the crossed identity
applied to $s(hg)s(g)^{-1}$ and $s(g)$. On each such orbit the coefficients
sum to zero by `orbitNorm_coeff`. This proves the assertion and reduces
injectivity to the stated test.

For surjectivity, `orbitNorm_snd_surjective` puts the augmentation
coordinate of a fixed vector on a single representative of each orbit
and zero elsewhere. Its norm recovers the coordinate since translation
is free. Its total sum vanishes since multiplying that sum by $|H|$
gives the sum of the norm, which is zero in the integers. Subtracting
the resulting norm in $B$ leaves a fixed vector of the form $(a,0)$.
