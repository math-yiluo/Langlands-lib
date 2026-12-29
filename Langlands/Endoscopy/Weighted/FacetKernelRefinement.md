# Refinement of the grade kernel by an enclosing grade

This module states `KernelSpecialLiftStatement`, a lifting property of the
grade kernel along an inclusion of compacts. It proves
`KernelRefinementStatement` of [FacetHeightLawInputs](FacetHeightLawInputs.md)
from it (`kernelRefinement_of_specialLift`). The module does not prove
`KernelSpecialLiftStatement`.

## Notation

Work in one field \(F\) with finite residue field \(k\). Let
`i : U.Inclusion U₀` be an inclusion of compacts at a position \(v\) and let
\(d\in\mathbb Q\). Write

- \(K\) for the compact `U.compact.K` of \(U\),
- \(A_v\) for the grade kernel `U.gradeKernel`, consisting of the elements of
  \(K\) whose permutation `U.gradePerm` of every grade `t.grade v d'` is the identity,
- \(\rho\) for `i.action d`, the permutation of the enclosing grade
  `t₀.grade v d` induced by an element of \(K\) through `i.map`,
- `i.jointPerm d = U.gradePerm.prod (i.action d)` and
  `i.jointKernel d` for its kernel, and
- \(K_0\) for the fixer of the base position \(v_0\), consisting of the elements \(g\)
  with `Y.C.Fixes v₀ g`, that is, of valuation height zero and preserving every
  split bound of \(v_0\). By `Chart.Base.points` these are the integral points
  `Y.base.model.integralPoints` of the base model.

## The statement

`KernelSpecialLiftStatement` has the binders and hypotheses of
`KernelRefinementStatement` without its parabolic and height data
(`T`, `q`, `J`, `g`, `H`). The remaining assumptions include good residue characteristic
(`WaldspurgerGood N (ringChar k)` with `Module.finrank ℤ D.X ≤ N`), the
transports `t` and `t₀` invariant under `e` and having `v₀` and `v` as
positions, inherited data `Y`, `Y₀`, residuals `Z`, `Z₀` and compacts
`U : Y.At Z`, `U₀ : Y₀.At Z₀`. For every inclusion `i` and every
\(x\in K\) with `U.gradePerm x = 1` there is \(y\in K\) with
`Y.C.Fixes v₀ y` and `i.jointPerm d y = i.jointPerm d x`.

Since `i.jointPerm d` is the pair of `U.gradePerm` and `i.action d`, the
conclusion says that \(y\in A_v\cap K_0\) and \(\rho(y)=\rho(x)\). Thus
every permutation of the enclosing grade induced by the grade kernel is
induced by an element of the grade kernel in the fixer of the base position.
With \(B\) the integral points of the base model, this is the hypothesis
`CosetAverage.Lifts` (module [FacetHeightCosets](FacetHeightCosets.md)) for
the restriction of \(\rho\) to \(A_v\), for all inclusions at once.

### Origin

This internal statement isolates the lifting condition needed by the
coset averaging lemma. A motivation comes from the proposed steps (S1)–(S2) in
[FacetHeightLawInputs](FacetHeightLawInputs.md), section "Grade kernels and
Waldspurger's pro-unipotent radicals". Suppose \(A_v=Z_bG_{v,+}\), where
\(Z_b\) is the bounded part of the centre, and suppose the pro-unipotent radical
\(G_{v,+}\) acts trivially on the enclosing grades. Write \(x=zu\) with \(z\in Z_b\) and
\(u\in G_{v,+}\). Then \(z=xu^{-1}\in K\), \(z\) is central of height zero,
so its adjoint action is trivial and it fixes \(v_0\), and
\(\rho(z)=\rho(x)\rho(u)^{-1}=\rho(x)\). So \(y=z\) satisfies the
conclusion, since \(u\in A_v\) also gives \(z\in A_v\).

The lift may depend on \(d\). The proof below uses only these lifts and
does not establish (S1) or (S2).

## Proof of `KernelRefinementStatement` from the statement

The first helper results belong to `Inherited.At`.

- `gradeKernel_le` gives \(A_v\le K\). By `mem_gradeKernel_iff`, an element of \(K\)
  lies in \(A_v\) exactly when `U.gradePerm` of it is trivial.
- By `positive_le_gradeKernel`, the kernel `U.compact.positive` of the reduction
  lies in \(A_v\), because `U.gradePerm` factors through the reduction
  `U.compact.red`. Hence \(A_v\) is open (`isOpen_gradeKernel`, from
  `Compact.kerOpen`), closed as an open subgroup, and compact as a closed
  subset of the compact \(K\) (`isCompact_gradeKernel`).

The next results belong to `Inherited.At.Inclusion`.

- `kernelAction i d` restricts `i.action d` to \(A_v\). It is
  locally constant (`locallyConstant_kernelAction`), as the composite of the
  locally constant `i.action d` with the continuous inclusion.
- By `jointPerm_eq_one_iff`, `i.jointPerm d g = 1` exactly when
  `U.gradePerm g = 1` and `i.action d g = 1`.
- By `kernelAction_ker_map`, the kernel of `kernelAction i d`, mapped into the
  ambient group, is `i.jointKernel d`.

`kernelRefinement_of_specialLift` takes the data of
`KernelRefinementStatement`. For \(a\in A_v\) it applies the hypothesis to
\(a\) viewed in \(K\) and obtains \(y\). The first component of the equality of
joint permutations puts \(y\) in \(A_v\), the second gives equal enclosing
permutations, and `Y.base.points` turns `Y.C.Fixes v₀ y` into membership in
the integral points. This is `CosetAverage.Lifts (kernelAction i d) B`.
`Inherited.Parabolic.heightMass_kernel` with the compact open subgroup
\(A_v\) and the locally constant `kernelAction i d` then gives, for the
translation \(g\) and height vector \(H\),

\[
\Pr_{b\in\ker\rho|_{A_v}}[H_Q(gb)=\mathrm{ev}_L(H)]
=\Pr_{b\in A_v}[H_Q(gb)=\mathrm{ev}_L(H)].
\]

Rewriting the kernel by `kernelAction_ker_map` gives
`J.fibreLaw (i.jointKernel d) g H = J.fibreLaw U.gradeKernel g H`, since
`fibreLaw` is `heightMass` at the evaluated height vector.
