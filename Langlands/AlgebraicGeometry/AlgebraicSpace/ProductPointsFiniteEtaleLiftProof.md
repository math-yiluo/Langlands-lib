# Proof of the finite étale lift in the proof of Proposition 5.2

`productPointsFiniteEtaleLift` proves `ProductPointsFiniteEtaleLiftStatement`, the lifting
assertion in the proof of Proposition 5.2 of Brian Conrad, *Weil and Grothendieck approaches
to adelic points* (December 31, 2011), printed pp.13–14: for a quasi-separated algebraic space
`X` over `Spec C` with an affine étale surjective chart `a : h_U → X` there is `d > 0` such
that points `x i ∈ X(O i)` with values in complete local `C`-algebras lift to a point of
`U(∏ B i)` for étale `O i`-algebras `B i` free of rank `d`, and `∏ B i` is étale and free of
rank `d` over `∏ O i`.

## The proof

1. `ProductPointsLocalLift.exists_local_lift_etale` gives `d > 0` and, for each complete
   local `C`-algebra `O` and `x ∈ X(O)`, an `O`-algebra `O'` that is étale with a basis
   indexed by `Fin d`, and a point `u' ∈ U(O')` with `a(u')` equal to the image of `x` in
   `X(O')`. The bound `d` is `D!` for a bound `D` on the degrees of the fibres of the chart.
   The algebra `O'` is a power `E^k` of `E = O[X]/(m)`, where `m` is a monic lift of the
   minimal polynomial of a primitive element of a finite separable extension `L` of the
   residue field over which the residue point of `x` lifts to `U`, and `k [L : κ] = D!`.
   `E` is étale by `ProductPointsFiniteEtale.etale_adjoinRoot` and
   `ProductPointsFiniteEtale.separable_of_reduction`, and it is henselian, so the residue
   lift extends to `E`.
2. Apply this to every `O i` and `x i`, and choose the algebras `B i`, bases `b i` and points
   `u i ∈ U(B i)`. This gives items 1 and 2 of the statement.
3. `ProductPointsFiniteEtale.etale_pi b` shows that `∏ B i` is étale over `∏ O i`, and
   `ProductPointsDescent.piBasis b` is a basis with `d` elements. This gives items 3 and 4.
4. Since `U` is affine, `SpaceProductPoints.exists_pi_point` gives `u ∈ U(∏ B i)` whose
   projection to `U(B i)` is `u i` for every `i`.
5. For every `i`, the image of `a(u)` in `X(B i)` is `a(u i)`, by naturality of `a`
   (`ProductPointsLocalLift.uliftYonedaEquiv_symm_changeRing`), and `a(u i)` is the image of
   `x i` by step 1. This gives item 5.

## Relation to Conrad's proof

Conrad takes the unramified extension `O_v'` of degree `N!` of each `O_v` and obtains the lift
`u_v'` over it. The proof here takes the power `E^k` described in step 1, because a general
complete local ring need not have a local finite étale extension of the required degree.
Conrad obtains that `∏ O_v'` is finite étale over `∏ O_v` by writing it as `R[t]/(f)` for one
monic polynomial `f = (f_v)`. The proof here uses the criterion of `etale_pi` instead: the
product is free of finite rank and unramified, and unramifiedness is checked through the
comparison of `(∏ B i) ⊗ (∏ B i)` with `∏ (B i ⊗ B i)`.

Conrad then descends `π ∘ u'` to a point of `X_S(∏ O_v)` by étale descent for the
`Z/(d)`-torsor `∏ O_v → ∏ O_v'`. That step is not part of this module. In the Library it is
`SpaceProductPoints.separatedProductPoints_surjective`. That proof chooses its own lifting
algebras through the finite free lifting result `ProductPointsLocalLift.exists_local_lift`,
and descends by the fppf sheaf condition of the separated space `X` for the single covering
`Spec ∏ B i → Spec ∏ O i` (`ProductPointsDescent.exists_changeRing_eq`). It uses that
`∏ B i` is free of rank `d > 0` over `∏ O i` and that `X` is separated; it uses neither
étaleness nor a group action.
