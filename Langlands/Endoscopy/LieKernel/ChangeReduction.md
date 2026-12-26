# The normalized kernel under a change of Fourier pairing and torus measures

The module `Langlands.Endoscopy.LieKernel.ChangeReduction` proves
`KernelChangeStatement` (module `Langlands.Endoscopy.LieKernel.Change`) from two
other statements of the Library:
```
ChangeReduction.kernelChange_of (hF : FourierStatement.{u})
    (hR : RegularLocusStatement.{u}) : KernelChangeStatement.{u}
```
`FourierStatement` (module `Langlands.Endoscopy.LieKernel.Fourier`) is the pair
`SelfDualChangeStatement ∧ TestFourierStatement`, and `RegularLocusStatement` is in
`Langlands.Endoscopy.LieKernel.Regular`. The companion `NormalizationStatement` of
that module is not used: the argument below does not need the toral factor $b$ of a
normalization to be locally constant.

## Notation

$P,Q$ are kernels (`Kernel.IsKernel`) for the Fourier pairings $(\psi,B)$ and
$(\psi',B')$, and $\tau$ is an automorphism of $\mathfrak g$ with
$\psi'(B'(v,w))=\psi(B(v,\tau w))$; it commutes with the rational adjoint action
(`ChangeAutomorphism.pairing_change_smul`). For regular $x$ let $T_x$ be its rational
stabilizer (`torus G x`), $\mathfrak t_x$ its Cartan subspace, and
$\delta(x)=|D(x)|_F^{1/2}$ (`lieDiscriminantFactor`). Put
$$
s=|\det\tau|_F^{1/2},\qquad r(x)=|\det(\tau|_{\mathfrak t_x})|_F^{1/2}
\quad(\texttt{ChangeReduction.cartanFactor}).
$$
The normalized orbital integral is
$$
J(x,f)=\delta(x)\int_{T_x\backslash G(F)}
  f(\operatorname{Ad}(g^{-1})x)\,d\nu(g),
$$
where $\nu$ is the quotient of $dg$ by $dt_x$. The integrand depends only on
$T_x g$ because $\operatorname{Ad}((tg)^{-1})x=\operatorname{Ad}(g^{-1})x$ for
every $t\in T_x$. This is the quotient `LeftQuotient` used in `integral_transport`.
Let $dt^Q_x=c(x)\,dt^P_x$ with
$c(x)>0$ for regular $x$, as in the statement.

## Comparing the orbital integrals

- `ChangeReduction.exists_dg_eq_smul`: two Haar measures on the locally compact group
  $G(F)$ are proportional, $dg_Q=k\,dg_P$ with $k>0$
  (`Measure.isMulLeftInvariant_eq_smul`).
- `ChangeReduction.integral_transport`: on one closed subgroup $H$, if
  $dg=k\,dg'$ and $dh=c\,dh'$, then $c\int\varphi\,d\nu=k\int\varphi\,d\nu'$ for the
  quotient measures, by the uniqueness of quotient measures
  (`smul_eq_smul` of the compatibility of `SimultaneousTransfer.OrbitMeasure`).
- `ChangeReduction.J_change`: for regular $x$ and every Schwartz–Bruhat $f$,
  $$
  c(x)\,J_Q(x,\widehat f^{\,Q})=k\,r(x)\,J_P(\tau x,\widehat f^{\,P}).
  $$
  `TestFourierStatement` gives $\widehat f^{\,Q}(y)=s\,\widehat f^{\,P}(\tau y)$, and
  by equivariance
  $\widehat f^{\,Q}(\operatorname{Ad}(g^{-1})x)
  =s\,\widehat f^{\,P}(\operatorname{Ad}(g^{-1})\tau x)$. The
  element $\tau x$ is regular with $T_{\tau x}=T_x$ (`ChangeCartan.regular_map`,
  `ChangeCartan.torus_map`), and coherence of the torus measures of $P$, applied to the
  identity conjugation, gives $dt^P_{\tau x}=dt^P_x$ as measures on $G(F)$. Hence
  $dt^Q_x=c(x)\,dt^P_{\tau x}$ on the same subgroup, and `integral_transport` gives
  $c(x)\,J_Q(x,\widehat f^{\,Q})=k\,s\,\delta(x)\,\delta(\tau x)^{-1}J_P(\tau x,\widehat f^{\,P})$.
  The factor identity $r(x)\delta(\tau x)=s\,\delta(x)$
  (`ChangeCartan.factor_identity`) finishes the proof.

## Comparing the normalizations

- `ChangeReduction.dx_change`: $dY_Q=s\,dY_P$ for the ambient self-dual measures, by
  `SelfDualChangeStatement` for the forms $B,B'$ on $\mathfrak g$.
- `ambientExponential_smul`, `cartanExponential_smul`: the exponential comparisons
  `AmbientExponential` and `CartanExponential` are preserved when both measures are
  multiplied by the same scalar.
- `ChangeReduction.normalizationChange`: a normalization $(a,b)$ of $P$ gives the
  normalization $(a',b')$ of $Q$ with
  $$
  a'=\frac{a\,k}{s},\qquad b'(y)=\frac{b(y)\,c(y)}{r(y)} .
  $$
  Indeed $a'\,dY_Q=k\,(a\,dY_P)$ against $dg_Q=k\,dg_P$, and, by
  `ChangeMeasures.dZ_change`, $b'(y)\,dZ^Q_y=c(y)\,(b(y)\,dZ^P_y)$ against
  $dt^Q_y=c(y)\,dt^P_y$.
- `ChangeReduction.c_eq_of_sendsTorus`: if $g$ conjugates $T_z$ onto $T_y$, then
  $c(y)=c(z)$. Coherence of both families of torus measures gives
  $c(y)\,dt^P_y=dt^Q_y=\operatorname{Ad}(g)_*dt^Q_z=c(z)\operatorname{Ad}(g)_*dt^P_z
  =c(z)\,dt^P_y$, and a Haar measure on the locally compact group $T_y$ determines the
  scalar (`ofReal_smul_injective`).

## The pointwise law

`ChangeReduction.iHat_change`: for regular $x,z$,
$$
\widehat i_Q(x,z)=\frac{c(z)\,r(x)}{c(x)\,r(z)}\,\widehat i_P(\tau x,z).
$$
Fix a normalization $N=(a,b)$ of $P$ and let $N'=(a',b')$ be the normalization of
$Q$ above.

1. *A neighbourhood of $z$.* The last clause of `RegularLocusStatement`, at $z$ and
   (through the continuity of $\tau$) at $\tau z$, together with the local constancy
   of $\widehat i_P(\tau x,\cdot)$ and $\widehat i_Q(x,\cdot)$ (`IsKernel.locallyConstant`),
   gives an open $U\ni z$ on which every $y$ is regular, $\delta(y)=\delta(z)$,
   $\delta(\tau y)=\delta(\tau z)$, some rational $g$ conjugates $T_z$ onto $T_y$,
   $\widehat i_P(\tau x,y)=\widehat i_P(\tau x,z)$ and
   $\widehat i_Q(x,y)=\widehat i_Q(x,z)$. On $U$ also $c(y)=c(z)$
   (`c_eq_of_sendsTorus`) and $r(y)=r(z)$, by the factor identity at $y$ and at $z$.
2. *A test function.* Let $L$ be a compact open subgroup with $z+L\subseteq U$
   (`CompactOpenExhaustion.exists_subset`), $W=z+L$, and $f=\mathbf 1_W$, a
   Schwartz–Bruhat function. With $g=\mathbf 1_W/b$ the two integrands of
   `Kernel.Represents` are, by `Kernel.density` and step 1,
   $$
   f\cdot\mathrm{density}_{N'}(x,\cdot)=A_Q\,g,\quad
   A_Q=\frac{a\,k\,r(z)}{s\,c(z)\,\delta(z)}\,\widehat i_Q(x,z),\qquad
   f\cdot\mathrm{density}_{N}(\tau x,\cdot)=A_P\,g,\quad
   A_P=\frac{a}{\delta(z)}\,\widehat i_P(\tau x,z).
   $$
   So `Represents` for $Q$ at $x$ with $N'$, for $P$ at $\tau x$ with $N$, and
   $dY_Q=s\,dY_P$ give $J_Q(x,\widehat f^{\,Q})=s\,A_Q\,I$ and
   $J_P(\tau x,\widehat f^{\,P})=A_P\,I$ with $I=\int g\,dY_P$.
3. *Cancellation.* If both coefficients vanish there is nothing to prove. Otherwise
   one of $A_Q,A_P$ is nonzero, and the integrability clause of `Represents` makes
   $g$ integrable. Since $g>0$ on the nonempty open set $W$ and $g=0$ off $W$, and
   the Haar measure $dY_P$ charges open sets, $I>0$. Substituting into `J_change`
   gives $c(x)\,s\,A_Q=k\,r(x)\,A_P$, which is the asserted law.

## Assembly

`ChangeReduction.kernelChange_of` assembles the statement. Existence and uniqueness of
$\tau$ is `ChangeAutomorphism.existsUnique_pairing_change`, equivariance is
`ChangeAutomorphism.pairing_change_smul`, and $r$ is `cartanFactor`. At regular $x$:
regularity of $\tau x$ (`ChangeCartan.regular_map`), $T_{\tau x}=T_x$
(`ChangeCartan.torus_map`), $r(x)>0$ (`ChangeCartan.sqrt_det_pos`), the restriction
$e=\tau|_{\mathfrak t_x}$ (`ChangeCartan.restrictEquiv`, with $r(x)$ equal to its
square-root absolute determinant by definition), $dZ^Q_x=r(x)\,dZ^P_x$
(`ChangeMeasures.dZ_change`, using `IsKernel.haar` for both kernels) and the factor
identity (`ChangeCartan.factor_identity`). The pointwise law is `iHat_change`.

The statement's page records the source of the normalization: J.-L. Waldspurger,
*Le lemme fondamental implique le transfert* (1997), §3.2.
