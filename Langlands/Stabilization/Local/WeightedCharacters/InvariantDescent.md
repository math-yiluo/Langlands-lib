# Descent of invariant weighted characters

`InvariantDescentStatement` formalizes the passage from non-invariant to
invariant descent in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, X.4.2, pp. 1184–1186. It covers the compact recursion (1) on
p. 1186 and the recursion for ordinary Fourier coefficients on pp. 1183–1185.
The statement is conditional on the character and constant-term laws below.

Use the finite join semilattice of Levis over the inducing Levi $R$ and the
relative spaces $V_l=\mathcal A_R^l$ of `LeviTriangle`. Write $A_g$ for
tests with orbital quotient $Q_g$. The Levi maps $\phi_p^g$ in `CompactSystem`
are ordinary maps on almost compact tests or compact maps on compact tests.
They vanish unless $p\le g$ and induce the class map on the diagonal. For
fixed spectral data, `C.Recursion J I` says

$$
I_g([f])=J_g(f)-\sum_{p<g}I_p(\phi_p^g(f)).
$$

`ConstantTerms.test` sends $f$ to $f_l$ with any required auxiliary choices.
`ConstantTerms.orbital` sends $q$ to $q_l$ on the quotients. The required
compatibility `Splitting` is the identity cited as [81] 6.4(11) on p. 1185,
used here for the system under consideration. For $k\le p\le g$ it reads

$$
(\phi_p^g(f))_k=\sum_l d_k^g(p,l)\phi_k^l(f_l).
$$

No assumption says that arbitrary auxiliary test constant terms descend to
orbital classes. The coefficients are those of `LeviTriangle`, extended by
zero, and their symmetry in the two entries allows the order $m,l$.

* At a fixed regular parameter, take $J$ to be the weighted character of
  $\sigma$ and $I$ its invariant version. `onTests` forms
  $\sum_l d_R^g(m,l)J_l(f_l)$, the input for the induced representation by
  non-invariant descent ([81] 5.4(iv) as cited on p. 1184). The corresponding
  `onClasses` sum with $I_l(q_l)$ satisfies the induced recursion and equals
  its canonical solution `compactTheta` on representatives.
* With $Y$ the fibre over $X$ of the height projection to $\mathcal A_m$,
  supply its measure and a row of Fourier coefficients for each $y\in Y$.
  Assume the two recursions, integrability of the constant-term evaluations
  only where $d_R^g(m,l)\ne 0$, and the formula for $J_{\rm ind}$ after
  Fourier inversion on p. 1185. Then
  $$
  I_{\rm ind,g}(q)=\sum_l d_R^g(m,l)\int_Y I_{y,l}(q_l)\,d\mu(y).
  $$
  This includes counting measure. The measure space is arbitrary in Lean.

The induced rows are understood to be extended by zero when $m\nleq g$.
The statement does not establish the representation-theoretic input laws,
compact support on the fibre or Fourier inversion.
