# Boundary for the auxiliary torus sequence

The torus sequence used in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.9, pp. 51–53, gives a boundary on passing to coinvariants.
Here we construct that map for the auxiliary datum of
`Langlands.Endoscopy.ConnectedCentreDatum`.

Write $X,Y$ for the original character and cocharacter lattices, $Q$ for
the root lattice and $Y_1=(Q\times X)^*$ for the auxiliary cocharacter
lattice. Restriction $(q,x)\mapsto q+x$ has kernel the copy of $Q$ given
by $q\mapsto(q,-q)$. Restricting functionals to this copy gives
`quotientCochar`. The resulting sequence

$$0\longrightarrow Y\longrightarrow Y_1\longrightarrow Q^*\longrightarrow 0$$

splits as a sequence of abelian groups. `liftCochar` extends a functional
on $Q$ using first projection. `retractCochar` evaluates on $(0,x)$ and
uses the perfect pairing. The two decompositions of a functional add up
to the original functional by `splitCochar`. The Weyl action fixes every
$(q,-q)$ by `restrict_weyl` and `snd_weyl`, so it acts trivially on $Q^*$.

Given $w:I\to W$ and $s\in W$, lift $z\in Q^*$ to $b$ using
`liftCochar`. The difference $s^*b-b$ for the auxiliary coweight map
lies in the copy of $Y$ by `embed_retract_difference`. Its class in
$Y_I$ defines `boundary D w s`. This convention takes the difference
for the left action of $s^{-1}$. When $s\in w(I)$, changing the lift
adds a difference from $Y$, zero in the coinvariants. The formula for
any lift is `boundary_quotientCochar`. Cyclicity is unnecessary for
this construction.
