# The scalar equation and central equivariance of real epsilon

`realEpsilonCenter` proves [RealEpsilonCenterStatement](RealEpsilonCenter.md).
The two conclusions correspond to Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, IX.8.2 (6), pp. 1114–1115, and IX.8.3
(1), pp. 1116–1117. The scalar equation used on p. 1117 is the one displayed
on p. 1114, despite the reference to 8.1(6).

## Differentiation on an open set

Write $P(\partial)$ for `constantCoefficientOperator P`. Suppose $g=\phi-\psi$
on an open set $U$ where $\phi$ and $\psi$ are smooth. Then $g$ is smooth
there too. The lemma `operator_sub_on` gives
$$
 P(\partial)g=P(\partial)\phi-P(\partial)\psi\quad\text{on }U.
$$
It proceeds by polynomial induction. The zero monomial acts as the identity,
so `eval_const` gives the action of any constant by scalar multiplication.
Addition follows from linearity of `evalOp` in the symbol. For $P X_i$,
`eval_var` applies `fderiv_constantCoefficientOperator` in the direction of
the $i$th coordinate vector. At each point of $U$ the induction hypothesis
is an equality on a neighbourhood, so the Fréchet derivatives agree there.
The functions $P(\partial)\phi$ and $P(\partial)\psi$ are smooth on $U$ by
`contDiffOn_constantCoefficientOperator`, which justifies the derivative
rule for their difference. This argument uses only the values on $U$.

## Cancelling the larger Levi terms

On $U=T.\mathrm{domain}$ write $J_f$ and $I_f$ for the endoscopic and
ordinary integrals and put $\varphi_f=J_f-I_f$. The two systems in
`Torus.Equations` have the same diagonal symbol $P=\mathrm{hc}(z)$.
For each larger Levi the induction hypothesis identifies the corresponding
rows on $U$. Locality of their common operator gives equality of its two
outputs there. The finite sums thus cancel term by term. For **any** $g$
that agrees with $\varphi_f$ on $U$, the local claim `scalar` now gives
$$
 \varphi_{zf}=P(\partial)J_f-P(\partial)I_f=P(\partial)g
 \quad\text{on }U.
$$
The last equality uses `operator_sub_on`. Taking $g=\varphi_f$ gives (6).

## Evaluating the compact correction

Fix a regular generator and a covering chart with both systems and the
radial identity. Write $v(q)$ for the orbital values of a Levi class $q$
on this chart. At every $Y\in U$ the chart supplies a transfer presentation
of its regular generator. The chosen correction $q_f$ evaluates there to
the compact defect. By `ComponentLink` this is the sum of the orbital
value of the theta difference $\Theta_f$ and the invariant defect.
Consequently the identity `rep` holds on the entire open set,
$$
 v(\epsilon(f))=v(q_f)-v(\Theta_f)=\varphi_f.
$$
Applying `rep` at $zf$, `scalar` with $g=v(\epsilon(f))$, and `Torus.Radial`
in succession yields
$$
 v(\epsilon(zf))=\varphi_{zf}=P(\partial)v(\epsilon(f))
 =v(z_{\tilde M}\epsilon(f)).
$$
In particular the values agree at the chosen generator. Since the regular
generators separate classes by `Locus.separates`, this proves (1) for every
choice supplied by `AdmitsCorrection`.
