# Specialization of the λ-adic trace of a normal inclusion

The computation of the Lefschetz number in Kottwitz (1992), §5,
pp. 661–662, uses the Hecke correspondence on the special fibre. This
module specializes the trace along a normal inclusion of Harris CM
levels, the finite étale pushforward used in the normal-refinement
description of a Hecke operator.

Use the PEL data, coefficient system and model hypotheses of
[`HarrisKottwitzNormalModelSpecialization`](HarrisKottwitzNormalModelSpecialization.md).
In particular \(V\) is a normal small level in \(U\), the quotient
\(U/V\) has a finite enumeration, and the smooth proper coefficient
models \(M_U\) and \(M_V\) are over the trait at a finite place \(v\).
The inclusion extends to a finite étale map \(\Psi\) over the trait.
The model deck maps lie over \(\Psi\) and restrict to the specified
generic deck transformations. Let \(e\) be an admissible scale for
the inclusion, \(d\) a cohomological degree, and \(r\) the rational
prime of the coefficient place \(\ell\). The cohomology uses the derived
categories for the geometric generic coefficient sheaves and the
coefficient modules.

For each model use the inverse system of degree-\(d\) cohomology of
its geometric special fibre, with coefficients the restrictions of
its model sheaves at each torsion stage. Set \(a=r^e\) and
\(N=a(a|U/V|)\). The morphism
`cmHarrisSpecialNormalModelTraceNatTrans` from the system for \(M_V\)
to that for \(M_U\) has components \(N\) times the stage traces
`cmHarrisSpecialNormalModelStageTrace`. The generic system has a
natural transformation with components \(N\) times the generic stage
traces, given by `StagewiseTrace.actionNatTrans`. The comparison
`cmHarrisNormalModelStageTrace_specialization` intertwines the
traces multiplied by \(|U/V|\) at every stage. Multiplying further
by \(a^2\) identifies the prescribed special components with the
components of the generic natural transformation transported by the
specialization isomorphisms. This proves their naturality.

For a place \(\lambda\) of \(K\) above \(\ell\),
`cmHarrisSpecialNormalModelLambdaTrace` takes the inverse limit of
this natural transformation, extends scalars to \(K_\lambda\), and
divides by \(N\). The theorem
`cmHarrisNormalModelLambdaTrace_specialization` proves that this map
intertwines with `cmHarrisLambdaNormalTrace` under
`cmHarrisLambdaSpecializationIso` at both levels. The proof takes
limits of the commutative square of natural transformations, uses
the comparison between the underlying limit of Galois actions and
the limit of the underlying modules, and extends the resulting
equality to \(K_\lambda\) with the same normalization on both sides.
With the tower fixed-vector comparison,
`cmHarrisNormalLevelHeckeOperator_specialization` applies
`cmHarrisLambdaNormalTrace_eq_levelHeckeOperator` to obtain the
corresponding identity for the level operator at the identity double
coset.

Robert E. Kottwitz, *On the \(\lambda\)-adic representations associated
to some simple Shimura varieties*, Invent. Math. 108 (1992), §5,
pp. 661–662.
