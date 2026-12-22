# Weyl integrals across an isomorphism of groups

Module: `Langlands.Endoscopy.GenericIntertwining.RealizesTransport`, namespace
`Langlands.Endoscopy.GenericIntertwining`.

## Setting

`e : H ≃ₜ* G` is an isomorphism of topological groups. `t : D'.Transport e D` and
`s : E'.Transport e E` say that `e` carries the parabolic subgroups `D'`, `E'` of `H`, with their
Levi subgroups and unipotent radicals, onto those of `D`, `E` of `G`. The module
`ParabolicTransport` moves a Weyl lift `a : Lift D E` to `a.transport t s : Lift D' E'`, with
representative `e.symm a.rep`. It moves an intertwining operator
`J : (D.ind π).IntertwiningMap (E.ind (a.act π))` to `a.transportOperator t s π J`, an operator
for the restriction `π ∘ t.leviEquiv` of the inducing representation to the Levi of `D'`.

The predicate `a.Realizes π μ J` of `WeylProduct` says that `J` is given by the unnormalized Weyl
integral of `a` for the measure `μ` on the Weyl quotient `a.domain`. For every section `f` and
every point `g`, `HasWeylIntegral` holds for `f` at `g`, with value `(J f)(g)`. The integral is a
weak integral tested by the smooth dual of the inducing representation (`HasIntegral` of
`HarmonicAnalysis.SmoothWeakIntegral`).

The intertwining operators of AGIKMS (Atobe, Gan, Ichino, Kaletha, Mínguez, Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504), §1.8,
are given by this integral where it converges. This module shows that the integral is compatible
with the transport of operators of `ParabolicTransport`.

## Declarations

For a representation `ρ` of a topological group `M` and a continuous isomorphism
`φ : M' ≃ₜ* M`:

- `dual_comp_apply`: the contragredient of `ρ ∘ φ` acts at `k` as the contragredient of `ρ` at
  `φ k`.
- `isSmoothVector_dual_comp_iff`: a linear functional is smooth for the contragredient of `ρ ∘ φ`
  if and only if it is smooth for the contragredient of `ρ`. An open subgroup fixing it is pulled
  back along `φ.symm` in one direction and along `φ` in the other.
- `hasIntegral_comp_equiv φ q hq h`: if `F` has weak integral `w` for `ρ` and `μ`, and
  `q : Y ≃ᵐ X` carries `ν` to `μ`, then `F ∘ q` has weak integral `w` for `ρ ∘ φ` and `ν`. Each
  smooth test functional for `ρ ∘ φ` is one for `ρ`. Integrability and the integral are carried
  along `q` by `MeasurePreserving.integrable_comp_emb` and `MeasurePreserving.integral_comp'`.

For a transport `t` of `D'` onto `D` along `e`:

- `Parabolic.Transport.radicalEquiv t : D'.N ≃ₜ* D.N` is the restriction of `e` to the unipotent
  radicals. `radicalEquiv_apply` records that it acts as `e`.

For a Weyl lift `a : Lift D E` and transports `t`, `s`:

- `Lift.transport_movedRadical`: the subgroup of `E'.N` defining the Weyl quotient of
  `a.transport t s` is the preimage under `s.radicalEquiv` of the subgroup of `E.N` defining the
  Weyl quotient of `a`. The proof conjugates by the representatives and uses `t.radical`.
- `Lift.transportQuotient a t s : (a.transport t s).domain ≃ₜ a.domain`, for nonarchimedean `G`
  and `H`. It sends the class of `y` to the class of `s.radicalEquiv y` (`transportQuotient_mk`,
  by definition). It is the homeomorphism of left quotients that
  `QuotientIntegration.leftQuotientHomeomorphOfOpenHom` gives for the open surjection
  `s.radicalEquiv`, using `transport_movedRadical`.

For nonarchimedean locally compact `G` and `H`, Borel measurable structures on both Weyl
quotients, a measure `μ` on `a.domain` and a measure `ν` on `(a.transport t s).domain` with
`hq : MeasurePreserving (a.transportQuotient t s) ν μ`:

- `Lift.hasWeylIntegral_transport a t s hq f x h`: let `f` be a section on `H`. If the section
  `(t.ind π).symm f` on `G` has Weyl integral `v` for `a` and `μ` at `e x`, then `f` has Weyl
  integral `v` for `a.transport t s`, `π ∘ t.leviEquiv` and `ν` at `x`. The integrand on the
  Weyl quotient of `a` is composed with `transportQuotient`. Its values are matched with
  `radicalEquiv_apply` and `e.symm_apply_apply`, and the weak integral is carried by
  `hasIntegral_comp_equiv`.
- `Lift.Realizes.transport hq hJ`: if `J` is given by the Weyl integral of `a` for `μ`, then
  `a.transportOperator t s π J` is given by the Weyl integral of `a.transport t s` for `ν`. The
  value of the transported operator at `x` is the value of `J` at `e x` (`transportOperator_eval`).
  So this is `hasWeylIntegral_transport` at every section and point.
- `Lift.Realizes.unique hcofinal hπ hJ hJ'`: suppose every open subgroup of the Levi of `D`
  contains a compact open subgroup, and `π` is smooth. Then two operators given by the Weyl
  integral of the same lift for the same measure are equal. At each section and point the two
  integrands agree on every class, and a weak integral is unique under these hypotheses
  (`SmoothWeakIntegral.HasIntegral.unique`).
- `Lift.transportOperator_eq_of_realizes hq hcofinal hπ hJ hR`: let `R` be an operator for
  `a.transport t s` given by its Weyl integral for `ν`. Suppose `π ∘ t.leviEquiv` is smooth and
  the Levi of `D'` has arbitrarily small compact open subgroups. Then `R` is the transport of any
  `J` given by the Weyl integral of `a` for `μ`. It combines `Realizes.transport` and
  `Realizes.unique`.

## Scope

These statements concern a single inducing representation, where the integrals converge. They do
not compare operators along a line of inducing representations at a point reached by meromorphic
continuation.
