# Evaluating the endoscopic compact integral

`EndoscopicFamily.endoscopicIntegral` proves `EndoscopicIntegralStatement`
for the single-datum formulas in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VIII.3.9, pp. 968–969. The support half
takes `StableSystem.StableSupportStatement` (VIII.2.5) as its hypothesis, as
the statement does.

`subtract_eval` commutes evaluation at $δ$ with `StableSystem.subtract`: the
recursive subtraction for the row of flipped forms $H \mapsto (cI_H)^{\mathrm{flip}}$,
evaluated at $δ$, is the recursive subtraction for the row $H \mapsto cI_H(δ)$.
The proof is by well-founded induction on the dimension `S.dim` of the ambient
node. Expand both sides with `StableSystem.subtract_apply` and evaluate the
finite sum term by term. Each lower stable value is by definition the
subtraction at the chosen lift `S.lift` of the transferred test, so the
induction hypothesis at the smaller node applies at that lift. Applying this
at a lift gives `stable_eval`, the same identity for `StableSystem.stable`.

`compactIntegral_apply` evaluates `compactIntegral` with `theta_apply` from
the module `EndoscopicThetaProof` and moves evaluation at $δ$ inside its
finite sum; `stable_eval` turns each summand into the stable value for the
fixed input $δ$. This is the elliptic formula, the first half of
`CompactIntegralStatement`.

In the principal case `principal_eq` from `EndoscopicThetaProof` cancels the
proper sum before evaluation, so `principalIntegral_eq` gives
`principalIntegral S cI G = cI G`. Expanding `stableIntegral`, which is the
subtraction of the row $H \mapsto cI_H(δ)$, with `StableSystem.subtract_apply`
gives the same cancellation after evaluation. Together these prove the formula
with the identity term on ordinary classes and its equality with the ordinary
compact form.

For `compactIntegralSupport` fix an ordinary test class. Apply the stable
support hypothesis to the rows $H \mapsto cI_H(δ_γ)$ and take, at every
parameter $s$, a compact set controlling the stable value at the transferred
test. The finite union of these compact sets is compact. Its saturation
contains each individual saturation, so a distribution whose support misses
it kills every summand of `compactIntegral_apply`. In the principal case
`principalIntegral_eq` reduces the support bound to the ordinary hypothesis.
