# Local factorization of the compact-finite residue from two global hypotheses

`KPExceptionalResidueLocalFactorizationKFiniteReduction` is the implication
from `KPExceptionalGlobalKernelKFiniteStatement` and
`KPEisensteinContinuationKFiniteStatement` to
`KPExceptionalResidueLocalFactorizationKFiniteStatement`, all at the same
universe. `kpExceptionalResidueLocalFactorizationKFinite_of_inputs` proves
this implication. It is a derived version of the argument of
`KPExceptionalResidueLocalFactorizationReduction` for the subspace
$\mathcal F$ of archimedean compact-finite Eisenstein sections. Both global
assertions remain hypotheses. Every use of analytic continuation below only
requires sections in $\mathcal F$.

Fix the Hilbert-symbol cover with its rational lift, an exceptional Eisenstein
character with exponent $l$, root characters and completed functions as in the
conclusion. Suppose the given family of Eisenstein series on the regular
domain $U$ has normalized residue $\theta$. For any finite place with the
specified compatible local data and long intertwining integral $I$, the aim
is to span $\mathcal F$ by images of local principal series intertwiners $T$
into $\mathcal F$ satisfying $\theta(Tx)=0$ whenever $Ix=0$.

## Constructing the long operator

Choose the covolume-one adelic Haar measure using compactness of the additive
adele quotient. In `exists_longMap_kFinite` take the longest permutation
`Fin.revPerm` in the continuation hypothesis and write $M$ for the resulting
family of operators. The longest permutation is its own inverse, giving the
required reversed height parameter in the dominant chamber. Intersect the
regular domain of $M$ with $U$. Openness and density follow already from the
meromorphicity hypotheses for the zero section evaluated at the identity.
Restrict both families and the limit for $\theta$ to the intersection. The
global kernel hypothesis gives a normalized limit $\widetilde I$ of $M$,
equivariance under translations preserving membership of the given section
in $\mathcal F$, and

$$
  \theta(f)=0 \quad\Longleftrightarrow\quad \widetilde I(f)=0
  \qquad(f\in\mathcal F).
$$

Two more properties are needed for the local argument.

* `kpLongIntertwining_add_smul_kFinite` proves linearity on the regular
  domain. For each evaluation point, apply the scalar meromorphic identity
  theorem using the nonempty open dominant chamber. There the constant-term
  theorem supplies integrability. Linearity of flat families and integrals
  gives the identity after cancelling the nonzero height character. Closure
  of $\mathcal F$ under linear combinations keeps every term in the domain
  of the hypotheses. `IsKPExceptionalResidue.add_smul_of_linear` passes the
  identity to the limit.
* `longLimit_law_kFinite` takes the left Borel transformation identities of
  the regular values supplied by continuation for the longest Weyl conjugate
  character. The same normalizing scalar multiplies both evaluations. The
  limit filter is nontrivial by density and meromorphicity of the completed
  functions. Uniqueness of limits gives the induced law for $\widetilde I$.

## Vanishing at a finite place

`longMap_eq_zero_kFinite` uses only linearity, the induced law and the stated
equivariance of the map on $\mathcal F$, together with the local and character
data. In rank zero, `HasKPIntertwiningIntegral.eq_zero_of_rank_eq_zero` gives
$x=0$ from $Ix=0$. Linearity gives vanishing at zero. In positive rank the
local Haar integral gives a nonzero intertwiner. Apply the general Jacquet
module criterion `apply_eq_zero_of_mem_ker_of_rightTranslationIntertwiners`
from `KPExceptionalLongResidueIntertwinerKernel` as follows.

* Translations through $j_v$ preserve $\mathcal F$ since their projection has
  trivial infinite component. Each adelic point factors as $y j_v(k)$ with
  $y$ commuting with the local image.
* The induced law implies invariance on the left by the embedded lifted
  unipotent radical.
* Take central elements of the local torus mapping into the power-center
  preimage for which the local inverse half-modulus cancels the adelic
  half-modulus. Exceptionality and the exponent condition give diagonal
  witnesses separating distinct Weyl twists of the central character. The
  two diagonal modulus formulas put these witnesses in the chosen set.
  On this set the induced law, cancellation and compatibility of the twisted
  central character give exactly the longest Weyl character required by the
  criterion.

Consequently $\widetilde I(Tx)=0$ for every local intertwining map into
$\mathcal F$ and every $x\in\ker I$. Since $Tx\in\mathcal F$, kernel
comparison gives $\theta(Tx)=0$. The span bound of
[KPPlaceSplitKFinite](KPPlaceSplitKFinite.md) now applies to the family
selected by this vanishing condition, proving the claimed inclusion.
