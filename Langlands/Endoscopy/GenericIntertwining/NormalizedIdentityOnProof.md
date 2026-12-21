# The normalized Weyl operator at the identity

`normalizedIdentityOn` proves `NormalizedIdentityOnStatement.{u, v}`. For a lift
`x : Lift D D` with `x.rep = 1` and scalar `1`, it suffices to assume that
\(R_{D\mid D}\) fixes every section. The result compares values at each `g` in
the common vector space `V`, since the output section is indexed by `x.act π`
and the input by `π`.

## Relation to the source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§A.6, p. 151, decompose the operator before Lemma A.6.1 as
\[
R_{P_1}(w,\pi_\lambda)
  = \ell(w,\pi_\lambda)\circ R_{w^{-1}P_2\mid P_1}(\pi_\lambda),
\qquad L(\widetilde w)f(g)=f(\widetilde w^{-1}g).
\]
Here \(P_1=P_2=D\), and `Lift.normalizedOperator` takes the scalar multiplying
\(L(\widetilde w)\) to be `1`. The theorem assumes the diagonal identity
for the same-Levi operator at `D` and makes no assumption about the other
diagonal operators in the family.

Source `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Lean proof

1. `Lift.pullback` conjugates `D.P` and `D.N` by `x.rep⁻¹`. Subgroup
   extensionality and `x.rep = 1` give `x.pullback.P = D.P` and
   `x.pullback.N = D.N`.
2. The local lemma `eval_same` handles the dependence of the section space on
   its parabolic. For any `Q : LeviParabolic D.M` with those two subgroup
   equalities, unpack `Q` and substitute for its subgroups. Its remaining
   fields are proofs, so proof irrelevance identifies it with `D.toLevi`.
   Now `hR` rewrites `R D.toLevi D.toLevi f` to `f`.
3. Expand the normalized operator as the composition above.
   `Lift.Transports.left_eval` evaluates the translated section as
   \(1\cdot(R_{x^{-1}D\mid D}f)(\widetilde x^{-1}g)\). The unit scalar and
   `x.rep = 1` reduce this to evaluation at `g`. Apply `eval_same` to
   `x.pullback` using the two equalities from the first step.
