# Proof of the two prime comparisons

`parameterFibre` uses `TorusComparisonAt` to obtain $u_1$ with the prescribed
values and the unique auxiliary character. `RelativeCharacterStatement`
supplies the split character and an ordinary cocycle $z_0=ku_0/r$. The two
twisted cocycle identities for $u_1$ and $f^*u_0$ have the same error term,
so `splitRatio` defines an ordinary cocycle $b$ by division. Pointwise
multiplication gives $z=f^*z_0\,b$ for the auxiliary ordinary parameter.
As $z_0$ and $a$ differ by a boundary, $Lz_0=La$. Naturality then gives
$Jz=(La\circ P)Jb$, the precise input to `PrimeFibreLaw`. This yields the
auxiliary comparison and the inverse central restriction for $\nu=Jb$.

To prove the global ratio in `compareFibreValues`, evaluate the toral
comparison with the nonvanishing genuine function $\chi$ and scalar one.
For $(x,y)$ in the pullback, take any root lift $r_*$ of their common image
$s$. The two lift formulas have a common factor $\chi(r_*)^{-1}$. Cancel
it to get
$$
  \chi(r_*)La(s)\nu(y)=I(r_*,x)\mu_1(x,y).
$$
The split comparison gives $\chi(r_*)La(s)=I(r_*,x)\mu(x)$, and cancellation
in the unit group proves $\mu_1(x,y)=\mu(x)\nu(y)$. For each $x$ over $t$,
choose $y$ using surjectivity of $P$ and cancel $\nu(y)$ in the auxiliary
comparison. This last step works even when the prime value vanishes.
