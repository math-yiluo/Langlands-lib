# Induction on archimedean local duals

This is the localization argument for induction dual to Levi restriction in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.2, I.5.5 and I.5.7, in particular (2) on p. 134. The orbital data can
be invariant or stable.

A `Parameter` gives a parameter on points and on regular indices. It requires
the smooth cutoff property of `ArchLocalization` over each finite set.
`finiteSupport` is support in finitely many fibers, as `mem_finiteSupport`
shows. If every fiber is covered by finitely many orbits and the parameter
is constant on each orbit, `finiteSupport_eq` identifies this space with
finite orbit support. In one direction we take the finite union of the
covers. In the other we take the image of a finite set of orbit indices.

Fix parameters $p,q$ for the ambient and Levi spaces. The inputs to
`Restriction` are a continuous linear map on the orbital quotients, a
continuous map $u$ from Levi to ambient parameters, and a locus of Levi
indices which detects vanishing near the relevant parameter sets. For
each index $j$ in this locus one assumes the restriction formula
$e_j(Rf)=c_j e_i(f)$ with $p(i)=u(q(j))$. This permits different choices
of Haar coordinates. The map and regular formula are hypotheses.

* If $u(Y)\subset X$ with both sets finite, `kernel` pulls a neighborhood
  of $X$ back under $u$. The regular formula on this neighborhood and
  detection give preservation of vanishing germs. Cutoffs and continuity
  then give the inclusion of closed kernels.
* `localRestriction` descends to the local quotients. `induce` acts on
  supported continuous forms by composition. `induce_local` proves that
  this agrees with precomposition on the local duals. For `induceAll` one
  takes $X=u(Y)$ for any finite parameter support $Y$ of the input.
* `induceOver` transports this construction along equalities identifying
  specified distribution spaces with the supported subspaces.
  `measuredInduction` tensors with the dual Haar lines and
  `measuredInduction_pairing` checks the transpose formula by reduction
  to the fixed Haar coordinates on each side.
