# Laurent families of genuine intertwiners and their composition

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
Proposition I.2.3(b), printed p. 63, and the regularization on printed
pp. 65–66, PDF pp. 30 and 33) continue the standard intertwining
operators from their convergence chamber. They multiply by reciprocal
Euler factors and observe that the result, applied to a vector of the
principal series whose parameters vary with the unramified twist, is a
polynomial in the parameters and their inverses. This module sets up
that notion of polynomial dependence for families of intertwiners
between genuine principal series of a cover of
\(\mathrm{GL}_{s+1}(F)\). It proves that composites of such families
have it again, and that two such families agreeing on a nonempty open
set of parameters are equal. The composition result is what one needs to
continue Proposition I.2.3(a), the composition of intertwiners, from the
convergence chamber to all parameters.

## Finite Laurent functions

`IsFiniteLaurentFunction φ`: the function \(\varphi\) on
\((\mathbb C^\times)^r\) is the evaluation of one finite Laurent
polynomial, an element of `AddMonoidAlgebra ℂ (Fin r → ℤ)` evaluated by
`Plancherel.finiteLaurentEvaluation` (module
`Langlands.Representation.Plancherel.RationalUnramifiedDensity`). Such
functions are closed under constants, sums, products, differences and
finite sums. Monomials \(\prod_i z_i^{m_i}\) are of this form, and so is
the composite with a permutation of the variables (`comp_perm`, proved
by induction over the Laurent polynomial). Two finite Laurent functions
that agree on a nonempty open set are equal (`eq_of_eqOn_open`), by
`Plancherel.finiteLaurent_eq_zero_of_eval_on_open`.

## Finite determination by scalar values

Write \(S_f\) for the scalar values of a vector \(f\) of the genuine
principal series, `KPPrincipalSeriesCharacter.scalarValue`; they
determine \(f\) (`scalarValue_injective`). The scalar values are
additive and homogeneous by definition (private lemmas
`scalarValue_zero`, `scalarValue_add`, `scalarValue_smul`,
`scalarValue_sum`).

`exists_finset_eq_zero_of_scalarValue`: for every open subgroup \(U\)
of the cover there is a finite set \(X\) such that a vector whose scalar
values are right \(U\)-invariant and vanish on \(X\) is zero. Every
point of the cover is \(u\,a\,c\) with \(u\) in the lifted unipotent
radical, \(a\) in the inducing subgroup and \(c\) in a fixed compact set
(`exists_decomposition` and `isCompact_cosetCompact`, module
`Langlands.Covering.KazhdanPatterson.KPScalarValueBounds`). Finitely
many right \(U\)-cosets cover the compact set; their representatives
form \(X\). The norm identity `nnnorm_scalarValue_mul` (module
`Langlands.Covering.KazhdanPatterson.KPAbsoluteTorusCharacter`) then
gives \(|S_f(uac)|=|a|\,|S_f(c)|\) with the absolute character
\(|a|\) of the inducing subgroup. Write \(c=x\,k'\) with \(x\in X\)
and \(k'\in U\); then \(S_f(c)=S_f(x)=0\) by invariance. The uniformizer is any element of order one
(`FML.ord_surjective_nonzero`).

`exists_scalarValue_expansion`: there are a finite set \(X\) and vectors
\(e_x\) with
\[
f=\sum_{x\in X}S_f(x)\,e_x
\]
for every \(f\) with right \(U\)-invariant scalar values. The map
\(f\mapsto(S_f(x))_{x\in X}\) on the subspace of such vectors is
injective by the previous lemma; a linear left inverse sends the
standard basis vectors to the \(e_x\).

This replaces, for the torus induction used here, the admissibility
argument behind the matrix form of intertwiners: an intertwiner is
determined on \(U\)-invariant vectors by finitely many scalar values.

## Transport of targets

`KPPrincipalSeriesIntertwiner.castTarget e J` transports the target of
an intertwiner \(J\) along an equality \(e\) of inducing data. It is
`Eq.ndrec`, kept behind a separate definition. When Lean's kernel compares
two different `Eq.ndrec` terms, it unfolds them and checks whether the
two endpoints of the transport equation are definitionally equal. For
Weyl pullbacks and unramified twists that check is very expensive. Two
`castTarget` terms are instead compared through their arguments. The
lemmas `castTarget_self`, `castTarget_eq_eqNdrec`, `castTarget_comp`,
`castTarget_smul` and `scalarValue_castTarget_apply` (transport does not
change scalar values) are proved by `subst` or by `rfl`.

## Laurent families

Let \(P_z\) be the unramified twist of \(P\) by
\(z\in(\mathbb C^\times)^{s+1}\) and let
`KPPrincipalSeriesCharacter.unramifiedSectionEquiv` identify the
principal series of \(P\) with that of \(P_z\) by multiplying scalar
values with the Iwasawa multiplier \(\Phi_z(x)=\prod_i z_i^{e_i(x)}\)
(module `Langlands.Covering.KazhdanPatterson.KPUnramifiedSections`).
`IsKPLaurentIntertwinerFamily hϖ hn P T R`: \(R\) is a family of
intertwiners \(R(z)\) from the principal series of \(P_z\) to that of
\(T(z)\), and for each vector \(f\) of the principal series of \(P\) and
each point \(x\) the scalar value of \(R(z)\) applied to the section of
\(f\) at \(z\), taken at \(x\), is a finite Laurent function of \(z\).

- `IsKPLaurentIntertwinerFamily.castTarget`: transporting all targets
  along equalities \(T(z)=T'(z)\) keeps the property.
- `IsKPLaurentIntertwinerFamily.eq_of_eqOn`: two Laurent families with
  the same targets that agree on a nonempty open set of parameters are
  equal, since all their scalar values are finite Laurent functions that
  agree there.
- `IsKPLaurentIntertwinerFamily.comp`: let \(R_2\) be a Laurent family
  out of the twists of \(P\) and \(R_1\) one out of the twists of \(Q\).
  Suppose the target of \(R_2(z)\) is \(Q_{z\circ\pi}\) for a fixed
  permutation \(\pi\). Then \(z\mapsto R_1(z\circ\pi)\circ R_2(z)\) is a
  Laurent family.

For the composite, fix \(f\) and \(x\). The scalar values of \(f\) are
right invariant under an open subgroup \(U_0\)
(`scalarValue_exists_openSubgroup`). Let \(K\) be the preimage of the
integral subgroup of \(\mathrm{GL}_{s+1}(\mathcal O_F)\), on which
\(\Phi_z\) is right invariant
(`kpUnramifiedIwasawaMultiplier_mul_integral`). Intertwiners preserve
right invariance of scalar values (`scalarValue_intertwiner_mul`), and so
do the unramified sections on \(K\)
(`unramifiedSectionEquiv_scalarValue_mul_integral`). Hence, for every
\(z\), the vector \(v_z\) of the principal series of \(Q\) whose section
at \(z\circ\pi\) is \(R_2(z)\) applied to the section of \(f\) has
scalar values right invariant under \(U_0\cap K\). They are
\[
S_{v_z}(y)=\Phi_{z\circ\pi}(y)^{-1}\,S_{R_2(z)f_z}(y).
\]
The expansion lemma for \(Q\) and \(U_0\cap K\), with \(X\) and \(e_y\)
independent of \(z\), gives
\[
S_{R_1(z\circ\pi)R_2(z)f_z}(x)=\sum_{y\in X}\Phi_{z\circ\pi}(y)^{-1}
 \,S_{R_2(z)f_z}(y)\,S_{R_1(z\circ\pi)(e_y)_{z\circ\pi}}(x).
\]
Each factor is a finite Laurent function of \(z\): the first is a
monomial in the permuted variables
(`isFiniteLaurentFunction_kpUnramifiedMultiplier_inv`), the second by
the hypothesis on \(R_2\), the third by the hypothesis on \(R_1\) and
`comp_perm`.
