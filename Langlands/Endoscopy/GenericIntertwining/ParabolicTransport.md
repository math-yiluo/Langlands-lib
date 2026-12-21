# Normalized parabolic induction across an isomorphism of groups

Module: `Langlands.Endoscopy.GenericIntertwining.ParabolicTransport`.

## Setting

`G` and `H` are topological groups in the same universe, `e : H ≃ₜ* G` an isomorphism of
topological groups, `D' : Parabolic H` and `D : Parabolic G` parabolic data (subgroups
`P = M ⋉ N` with `N` closed, module `Models`). For normalized induction both groups are
locally compact and nonarchimedean.

The intended case is `H = SO(2n, F)` realized as the determinant-one subgroup `special m d`
of the matrix group `O(2n, F)`, `G` the matrix model `points m d` of `SO(2n, F)`, and
`e = specialEquiv F m d` (module `Classical.TitsEvenFullTopology`). There the parabolic
`specialParabolic hf s` of `special m d` corresponds under `e` to
`standardParabolic F (stableFlag s)` of `points m d`, membership by membership. This is how
AGIKMS Remark D.2.2 (tex label `appa-o1`) passes between the identity component of `O(2n)`
and the group `SO(2n)` to which the connected-group results apply. The module itself is
general and does not refer to orthogonal groups.

## Declarations

- `Parabolic.Transport e D' D : Prop`. For every `x : H`, `x` lies in `D'.P`, `D'.M`,
  `D'.N` exactly when `e x` lies in `D.P`, `D.M`, `D.N` respectively (fields `parabolic`,
  `levi`, `radical`).
- `pullbackMap e R`. An intertwining map `R : ρ ⟶ σ` of representations of `G`, viewed as an
  intertwining map `ρ ∘ e ⟶ σ ∘ e` of representations of `H`; same underlying linear map
  (`pullbackMap_apply`).
- `pullbackEquiv f A`. For a monoid homomorphism `f : K →* L` and an equivalence
  `A : π ≃ σ` of representations of `L`, the equivalence `π ∘ f ≃ σ ∘ f`; same underlying
  linear equivalence (`pullbackEquiv_apply`).
- `Parabolic.Transport.leviEquiv t : D'.M ≃ₜ* D.M` and
  `Parabolic.Transport.parabolicEquiv t : D'.P ≃ₜ* D.P`, the restrictions of `e`
  (`GroupTransport.subgroupEquiv`), with coercion lemmas `leviEquiv_apply`,
  `leviEquiv_symm_apply`, `parabolicEquiv_apply`.
- `Parabolic.Transport.projection t p`. The Levi projections correspond:
  `leviEquiv (m'(p)) = m(parabolicEquiv p)`.
- `Parabolic.Transport.half t p`. The positive half moduli correspond:
  `δ_{P'}^{1/2}(p) = δ_P^{1/2}(parabolicEquiv p)`.
- `Parabolic.Transport.ind t π`. An equivalence of representations of `H` from the
  restriction along `e` of `D.ind π` to `D'.ind (π ∘ leviEquiv)`. It sends a section `f`
  to `f ∘ e`: `ind_eval` gives `(ind t π f)(x) = f(e x)`, and `ind_symm_eval` gives the
  inverse, precomposition with `e⁻¹`.
- `Parabolic.Transport.operator t s R`. For transports `t` of `D` and `s` of `E` along the
  same `e` and an intertwining map `R : D.ind π ⟶ E.ind σ`, the intertwining map
  `D'.ind (π ∘ leviEquiv) ⟶ E'.ind (σ ∘ leviEquiv)` obtained by conjugating `R` with
  `ind t π` and `ind s σ`. `operator_eval` evaluates it, and `operator_ind` states
  `operator t s R (ind t π f) = ind s σ (R f)`.
- `Lift.transport w t s : Lift D' E'`. For a Weyl lift `w : Lift D E` the lift with
  representative `e⁻¹(w.rep)` (`transport_rep`).
- `Lift.transport_levi`, `Lift.transport_levi_symm`. The Levi isomorphism of the transported
  lift corresponds to that of `w`: `leviEquiv ∘ (transport w).levi = w.levi ∘ leviEquiv`, and
  likewise for the inverses.
- `Lift.actEquiv w t s π`. The identity of the carrier, as an equivalence from the Weyl
  translate under the transported lift of `π ∘ leviEquiv` to the restriction along
  `leviEquiv` of the Weyl translate `w.act π`.
- `Lift.transportExtension w t π A`. For `w : Lift D D` and an extension
  `A : w.act π ≃ π` on the inducing space, the corresponding extension for the transported
  lift and `π ∘ leviEquiv`; same underlying linear map (`transportExtension_apply`).
- `Lift.transportOperator w t s π R`. For an operator `R : D.ind π ⟶ E.ind (w.act π)`,
  the operator `D'.ind (π ∘ leviEquiv) ⟶ E'.ind ((transport w).act (π ∘ leviEquiv))`:
  `operator t s R` followed by the pointwise map of `actEquiv`. `transportOperator_eval`
  evaluates it.
- `Lift.selfMap_transport`. For `w : Lift D D`, an operator `R` and an extension `A`,
  `ind t π (w.selfMap π R A f)` equals the extended self-map of the transported lift, with
  `transportOperator` and `transportExtension`, applied to `ind t π f`.
  `Lift.selfMap_transport_comp` states the same identity for the intertwining maps
  `ind t π ∘ (w.selfMap π R A) = (transported self-map) ∘ ind t π`.

## Mathematical content

If an isomorphism of locally compact groups `e : H → G` carries `P' = M' N'` onto
`P = M N`, then the modulus characters correspond, because Haar measure on `N'` is
carried to a Haar measure on `N` and conjugation by `p` corresponds to conjugation by
`e(p)`. The Levi projections correspond because `e` respects the decompositions. Hence
`f ↦ f ∘ e` maps the space of smooth sections of `Ind_P^G π` (normalized) bijectively onto
that of `Ind_{P'}^H (π ∘ e)` and intertwines right translation by `e(h)` with right
translation by `h`. Every intertwining operator between induced representations on `G`,
in particular the Weyl operator `R(w, π)` and the extended self-map `A ∘ R(w, π)` of AGIKMS
§1.8, corresponds to the conjugated operator on `H`, formed from the lift with
representative `e⁻¹(w)` and the same extension on the same inducing space.

## Provenance

Derived. The half-modulus and projection comparisons are
`Aubert.General.GroupTransport.closedHalfCharacter_transport` and
`Aubert.General.GroupTransport.projection_transport`. The section map is
`Induction.precomposeSmoothInducedGroupEquiv`. The self-maps are those of `Lift.selfMap`
in `Models`. The source context is AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv 2410.13504v3), §1.7–1.8 for normalized induction and
the extended intertwining operator, and Remark D.2.2 for the passage between `O_{2n}` and
`SO_{2n}`.
