# Proof of the geometric coefficient equations

The theorem
`Langlands.Stabilization.Descent.GeometricCoefficients.System.coefficientEquations`
proves `Langlands.Stabilization.Descent.GeometricCoefficients.System.CoefficientEquationsStatement`,
the five consequences of the recursion of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.2 (p. 694)
and VI.5.4 (p. 696), in the fixed orbital coordinates of the module
`GeometricCoefficients`. The five parts are the theorems
`System.satisfies_iff`, `System.transferred_eq`, `System.stableWith_eq`,
`System.AE_inner` and `System.SA_torus`. All names below are in the
namespace `Langlands.Stabilization.Descent.GeometricCoefficients`. Write
\(A_i\) for `(S.input i).invariant` and \(T_i^s(d)\) for
`S.transferred s i d`.

## Uniqueness of the recursion

`System.stableWith_satisfies` unfolds the well-founded fixed point
`stableWith s` with `WellFounded.fix_eq`. This gives
\(d_i=A_i-T_i^s(d)\) at every quasi-split inner entry \(i\) for
\(d=\) `stableWith s`, that is, `Satisfies s (stableWith s)`.

`System.satisfies_iff` proves the converse uniqueness. Let \(d\) satisfy
the recursion with the same sections \(s\). Well-founded induction on
`rank`, the Lie dimension of the simply connected cover of the derived
group, shows \(d_i=\) `stableWith s i`. By `Term.smaller` every lower
entry `child i j` has strictly smaller rank, so the two families agree
there by induction. Substituting them in the transfer sum gives the
equality at \(i\).

## Independence of the sections

`Input.IsStable.eval_lift`: two linear sections \(s,t\) of the map
`classOf` from the ordinary test quotient to the stable test quotient send
a stable test class \(x\) to elements with the same class \(x\). Their
difference lies in the kernel of the stable quotient, so a stable
functional takes the same value on both.

`Term.contribution_eq`: if every lower coefficient \(d_P\) is stable, the
finite sum `unionSum d O` over the corresponding stable classes is stable,
since each summand vanishes on a member of the kernel. Its composites
with the two sections are therefore the same linear functional on the
stable test quotient, by `eval_lift`. Hence the contribution of the term
is independent of the section.

`System.transferred_eq`: the hypothesis `StableBelow i` states stability
of `SA` on every class of each immediate lower entry. Applying
`contribution_eq` to each summand shows that \(T_i^s(SA)=T_i^t(SA)\) for
any two families of sections \(s,t\).

`System.stableWith_eq`: assume `StableBelow` at every quasi-split inner
entry and let \(s\) be a family of sections. By `transferred_eq`, the
transfer sum with \(s\) at \(SA\) equals the one with the chosen sections
`(S.input k).lift`, and `SA` satisfies the recursion for the chosen
sections by `stableWith_satisfies`. Hence `SA` satisfies the recursion
for \(s\), and `satisfies_iff` gives `stableWith s = SA`.

## The maximal term

`System.AE_inner`: for a quasi-split inner entry \(i\) the dependent
conditional in `AE` adds \(SA_i\) itself, so
\(A^{\mathcal E}_i=T_i(SA)+SA_i\) with the chosen sections. Substituting
\(SA_i=A_i-T_i(SA)\) from `stableWith_satisfies` cancels the two transfer
sums and leaves \(A_i\). Stability is not used.

## Tori

`Triplet.dimSC_torus`: let the group of the triplet be a torus. It is
commutative, and separated since it is affine, so
`IsDerivedSubgroup.commSourceIsoTrivial` identifies its derived group with
the trivial group scheme, a zero object among group schemes. Any two
morphisms to the derived group are therefore equal. In particular, the
identity and the zero endomorphism of the simply connected cover both
give the covering map when composed with it. Uniqueness in the universal
property of the cover, applied to the cover itself
(`IsSimplyConnectedCover.hom_ext`), makes them equal, so the cover is a
zero object. Its underlying scheme over the base is terminal, so its
points with values in the dual numbers form a subsingleton, and so does
its Lie kernel. Thus `dimSC`, the `finrank` of this kernel, is zero.

`System.SA_torus`: for a quasi-split inner entry \(i\) whose group is a
torus, `rank i = 0` by `dimSC_torus`. Every lower entry \(j\) would have
rank strictly smaller than zero by `Term.smaller`, so the index type of
the family of lower entries is empty. The recursion for `SA` from
`stableWith_satisfies` then subtracts an empty sum, and \(SA_i=A_i\).

## Assembly

`System.coefficientEquations` combines the five theorems for an
arbitrary number field \(F\), finite set of places \(V\) and system
\(S\).
