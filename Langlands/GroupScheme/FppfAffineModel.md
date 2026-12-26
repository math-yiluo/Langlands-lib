# Affine models of presheaf torsors with a section on an fppf cover

`FppfAffineModel.exists_affine_refinement` refines a flat surjective morphism
\(f:Y\to V\), locally of finite presentation, onto an affine scheme \(V\).
It gives an affine scheme \(C\) with a flat surjective morphism \(C\to V\),
locally of finite presentation, that factors through \(f\). The cover of \(V\)
by the affine opens of \(Y\) consists of open maps. Since \(V\) is
quasi-compact, finitely many of these opens suffice, and \(C\) is their
disjoint union.

The rest of the module concerns a presheaf \(F\) on schemes over an affine
base \(S\) with a simply transitive action `A` of an affine group scheme
\(G\) (a `PresheafTorsor.Action`). Let \(U\) be an affine object over \(S\)
whose structure map is flat, surjective and locally of finite presentation,
and let \(x\in F(U)\).

* `model` is the affine torsor `CocycleTorsor.torsor` of the difference
  cocycle of \(x\) on \(U\), and `modelAction` is its action.
* `coverSection` is the section \((g,c)\mapsto g\cdot c^*x\) of \(F\) over
  \(G\times U\). By `coverSection_matches` it takes equal values on points
  of \(G\times U\) with the same image in the model.

From here on, \(F\) is assumed to be a sheaf for the singleton presieve of
every flat surjective morphism locally of finite presentation (the hypothesis
`hF`).

* `universalSection` descends `coverSection` along the projection from
  \(G\times U\) to the model.
* `eval` sends a point \(Z\to\) `model` to the pullback of the universal
  section. It is natural (`eval_naturality`), sends the class of \((g,c)\) to
  \(g\cdot c^*x\) (`eval_mk`) and is equivariant (`eval_act`).
* `eval_injective` holds because the action on the model and on \(F\) are
  both simply transitive. For `eval_surjective`, take \(z\in F(Z)\). Over
  \(Z\times U\), the pullback of \(z\) is the translate by a unique point
  \(d\) of \(G\) of the pullback of \(x\). The class of \(d\) and the projection to \(U\) is a point of
  the model over \(Z\times U\). By injectivity it descends along the
  effective epimorphism \(Z\times U\to Z\), and the descended point
  evaluates to \(z\).
* `representation` records that the model represents \(F\). With \(G\) smooth,
  `smoothAffineModel` packages it as a `PresheafTorsor.SmoothAffineModel`.
