# Genuine cusp forms on a cover of the adelic general linear group

The module `Langlands.Covering.GenuineCuspForms` combines the genuine automorphic forms of
`Langlands.Covering.GenuineAutomorphicForms` with the constant terms of
`Langlands.Covering.GenuineConstantTerms`. It defines genuine cusp forms and the spaces they
form. Here `K` is a number field (`[NumberField K]`), `p : E →* AdelicGL K r` is a homomorphism
from a group `E` with a topology to `GL_r(𝔸_K)`, and `s : RationalGL K r →* E` is a homomorphism
from `GL_r(K)`. All declarations are in the namespace `Langlands.Covering.GenuineAutomorphic`.

## From automorphic forms to `s`-invariant functions

A genuine automorphic form is a function `φ : E → ℂ`, while constant terms are defined on the
space `rationalInvariantFunctions s` of continuous functions on `E` that are left invariant
under the image of `s`. The module passes between the two:

- `rationalInvariantFunctionsCoe s` is the complex linear map sending an element of
  `rationalInvariantFunctions s` to its underlying function `E → ℂ`
  (`rationalInvariantFunctionsCoe_apply`).
- `toRationalInvariantFunction hc hφ` is the element of `rationalInvariantFunctions s` given by a
  function `φ` with `hc : Continuous φ` and `hφ : IsRationalInvariant s φ`.
- For `ι : A →* E` and `ε : A →* ℂˣ`, `IsGenuineAutomorphicForm.toRationalInvariant H` and
  `IsSmoothGenuineAutomorphicForm.toRationalInvariant H` are the elements of
  `rationalInvariantFunctions s` given by a genuine automorphic form or a smooth genuine
  automorphic form `φ`. They use the continuity and the `s`-invariance contained in
  `IsGenuineAutomorphicForm p ι ε s φ` and `IsSmoothGenuineAutomorphicForm p ι ε s φ`.

## Cusp forms

From here on multiplication on `E` is continuous (`[ContinuousMul E]`), `𝔸_K / K` is compact
(`[CompactSpace (AdeleQuotient K)]`, as for the constant terms), and
`U : UnipotentLiftFamily p s` is a lift family. Such a family certifies that `p ∘ s` is the
rational embedding of `GL_r(K)` and provides continuous lifts of the unipotent radicals of the
standard maximal block parabolic subgroups; see `Langlands.Covering.GenuineConstantTerms`.

- `IsGenuineCuspForm ι ε U φ` says that `φ` is a genuine automorphic form
  (`IsGenuineAutomorphicForm p ι ε s φ`) whose constant terms along `U` vanish for every proper
  block shape: `IsCuspidal U` holds for the corresponding element of
  `rationalInvariantFunctions s`.
- `IsSmoothGenuineCuspForm ι ε U φ` is the same condition for a smooth genuine automorphic form
  (`IsSmoothGenuineAutomorphicForm p ι ε s φ`).

The vanishing condition runs over the standard maximal block parabolic subgroups `a + b = r` with
`a` and `b` positive, as in `IsCuspidal`. The page of `Langlands.Covering.GenuineConstantTerms`
explains how this compares with Cogdell's condition over all proper parabolic subgroups.

## The spaces of cusp forms

- `cuspidalFunctionsImage U` is the image of the cuspidal subspace `cuspidalFunctions U` under
  `rationalInvariantFunctionsCoe s`, a complex subspace of `E → ℂ`.
  `mem_cuspidalFunctionsImage_iff hc hφ` shows that a continuous `s`-invariant function lies in
  it exactly when the corresponding element of `rationalInvariantFunctions s` is cuspidal.
- For `hr : 0 < r` and `hp : IsOpenMap p`, the hypotheses under which
  `genuineAutomorphicForms p ι ε s hr hp` and `smoothGenuineAutomorphicForms p ι ε s hr hp` are
  subspaces, `genuineCuspForms ι ε U hr hp` is the intersection of `genuineAutomorphicForms` with
  `cuspidalFunctionsImage U`. Likewise `smoothGenuineCuspForms ι ε U hr hp` is the intersection
  of `smoothGenuineAutomorphicForms` with `cuspidalFunctionsImage U`.
- `mem_genuineCuspForms` and `mem_smoothGenuineCuspForms`: a function lies in these spaces
  exactly when it satisfies `IsGenuineCuspForm ι ε U` or `IsSmoothGenuineCuspForm ι ε U`.
- `genuineCuspForms_le` and `smoothGenuineCuspForms_le`: the cusp forms are contained in the
  corresponding spaces of automorphic forms.

## Independence of the lift family

Suppose that every element of the kernel of `p` is central (`hcent`) and killed by a fixed
positive integer `n` (`hn`, `hker`), as for the metaplectic covers. Then any two lift families
`U` and `U'` give the same constant terms, by `constantTerm_congr` of
`Langlands.Covering.GenuineConstantTerms`. Consequently

- `cuspidalFunctionsImage_congr`: `cuspidalFunctionsImage U = cuspidalFunctionsImage U'`;
- `genuineCuspForms_congr` and `smoothGenuineCuspForms_congr`: the spaces of cusp forms and of
  smooth cusp forms do not depend on the lift family.

## Sources and provenance

- J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GL_n*, Fields
  Institute lectures (2003), registered source `cogdell-2003-fields-lectures-www`:
  - Lecture 2, §5, Definition 2.5, printed p. 19 (PDF p. 23): an automorphic form on `GL_n(𝔸)`
    is a cusp form if its integrals along the unipotent radicals of all proper parabolic
    subgroups vanish;
  - printed p. 20 (PDF p. 24): the reduction to standard maximal parabolic subgroups for `GL_n`,
    and the notation `A_0` and `A^∞_0` for the subspaces of cusp forms among the automorphic
    forms and the smooth automorphic forms. `genuineCuspForms` and `smoothGenuineCuspForms` are
    the analogues of `A_0` and `A^∞_0` on the cover, restricted to genuine functions.
- S. Takeda, “Remarks on metaplectic tensor products for covers of GL_r,” Pacific J. Math. 290
  (2017), 199–230, registered source `takeda-2017-remarks-metaplectic-tensor-products`,
  Proposition 3.14 and its proof, printed p. 214 (PDF p. 17): the proposition refers to the space
  of cusp forms inside the space `A(M̃)` of automorphic forms on the cover `M̃(𝔸)` of a Levi
  subgroup, and the proof takes the cuspidality integrals along unipotent radicals `N(𝔸)` viewed
  in the cover through their splitting.

PDF page numbers count from one. The transport of Cogdell's definition to the cover is derived:
a genuine cusp form is a genuine automorphic form, in the sense of
`Langlands.Covering.GenuineAutomorphicForms`, that is cuspidal in the sense of
`Langlands.Covering.GenuineConstantTerms`.
