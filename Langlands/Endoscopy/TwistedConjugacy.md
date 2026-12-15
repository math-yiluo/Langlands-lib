# Rational classes in a geometric twisted orbit

In `Langlands.Endoscopy.TwistedConjugacy`, let $\Gamma$ act on a group $G$
by automorphisms and on a twisted space $X$ compatibly with both $G$-actions.
Fix $\delta\in X^\Gamma$. For $C=Z_G(\delta)$, the full geometric centralizer,
`ParametrizationStatement` asks for the pointed bijection
\[
 \{x^{-1}\delta x:x\in G\}^{\Gamma}/G^\Gamma
 \;\simeq\;\ker\bigl(H^1(\Gamma,C)\longrightarrow H^1(\Gamma,G)\bigr),
 \qquad [x^{-1}\delta x]\longmapsto [\sigma\mapsto x\sigma(x)^{-1}].
\]
The quotient on the left uses rational conjugation. The kernel on the right
is the inverse image of a single distinguished element of a pointed set.
The module constructs the invariant on transporters. It states the change,
reconstruction and bijection propositions without proving them.

## Relation to stable conjugacy

The source for the geometric conventions is C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016),
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
I.1.1, printed pp. 2–3, gives the twisted space and distinguishes $Z_G(\delta)$
from its identity component $G_\delta$. I.1.3, p. 5, requires for strong
regularity of a semisimple element that the full centralizer be abelian
and its identity component a torus. In the intended application take
geometric points over $\bar F$ in characteristic zero, $\Gamma=\Gamma_F$,
and a rational semisimple strongly regular $\delta$ with **connected**
geometric centralizer. Connectedness is an additional algebraic assumption
in this specialization. It does not refer to the topology on discrete points.

I.4.4, pp. 81–82, identifies stable conjugacy of strongly regular elements
with geometric conjugacy. Its more general semisimple criterion (st1) uses
$y^{-1}\delta y$ with $y\sigma(y)^{-1}\in I_\delta=G_\delta Z(G)^\theta$.
For connected centralizer this subgroup is the full centralizer. For arbitrary
disconnected centralizers the pointwise construction below uses the full
stabilizer throughout and makes no identification with (st1).

In the stable orbital sum of I.2.4, p. 34, for the auxiliary endoscopic
space and a strongly regular point, one sums over the rational conjugacy
classes in the stable class. Applying the displayed bijection to that space
in the connected case gives the index set for the sum. Each summand has its
own orbit integration variable on the left quotient by the rational
centralizer. This is distinct from the set indexing the summands.
`TwistedSpace.orbitalIntegral` uses this left quotient with a supplied
measure in the unweighted, trivial-character setting. Finiteness, compatible
measures, convergence, central characters and the discriminant normalization
in MW are separate from the parametrization.

## Construction and origin of the statements

The three propositions are derived from the orbit and cochain formulas.
They apply to abstract points in independent universes, without assuming a
field or algebraic group. `Datum` supplies the bitorsor, equivariance and
fixed base point. `Datum.orbit` is the range of `TwistedSpace.conj` at the
base point. `RationalPoint` intersects it with `MulAction.fixedPoints`.
`rationalSetoid` uses `TwistedSpace.IsConjugate` with `fixedGroup Γ G`.
The unit, inverse and product laws for rational conjugators follow from
`conj_mul`, so `RationalClasses` is the quotient by this equivalence relation.

`Cocycle Γ G` uses $z_{\sigma\tau}=z_\sigma\sigma(z_\tau)$.
`cohomologySetoid` identifies $z$ with $t$ if some $a\in G$ gives
$t_\sigma=a^{-1}z_\sigma\sigma(a)$ for every $\sigma$. Taking the inverse or
product of cochains gives symmetry or transitivity. `H1` is the quotient and
`neutral` is the class of the constant unit cocycle. For a group scheme $A$
over a field $F$ and an extension $L/F$ in the same universe, `schemeValues`
uses `GroupScheme.GaloisCocycle.value_mul` on $A(L)$ with its coefficient
action. `schemeClasses` maps the quotient by the Library's
`GroupScheme.Cocycle.cohomologySetoid` on the cover $\operatorname{Spec}L$
to the pointwise `H1` for $\operatorname{Aut}_F(L)$. Well-definedness follows
by evaluating a change of cochain at the identity and the arrow for $\sigma$
using `GaloisCocycle.value_twist`. In particular `schemeValues_coboundary`
evaluates the scheme coboundary of $x$ as $x\sigma(x)^{-1}$. This comparison
constructs a map and does not assume an equivalence for arbitrary extensions.

Write $p_x=x^{-1}\delta x$. Equivariance gives $\sigma(p_x)=p_{\sigma(x)}$
by `smul_conj`. Thus `centralizerAction` restricts the given action to $C$.
`includeCocycle` and `includeH1` forget the subgroup membership of each
value and of the witnessing cochain. The neutral class maps to the neutral
class, giving `neutralKernel` in `Kernel`.

A `Transporter` is an $x$ with $p_x$ fixed. Since $p_x=p_{\sigma(x)}$,
conjugating both by $\sigma(x)^{-1}$ gives $x\sigma(x)^{-1}\in C$.
`transporterCocycle` packages these values, using cancellation of
$\sigma(x)^{-1}\sigma(x)$ in the cocycle law. The cochain $x$ takes this
cocycle to the unit in $G$, so `invariant` has values in `Kernel`.
The following calculations motivate the precise statement targets.

* `TransporterChangeStatement` takes $p_y=r^{-1}p_xr$ for $r\in G^\Gamma$.
  Then $c=y(xr)^{-1}$ centralizes $\delta$ and $y=cxr$, so
  $z_y(\sigma)=c z_x(\sigma)\sigma(c)^{-1}$. This uses $a=c^{-1}$ in
  the setoid and yields equal invariants. Taking $r=1$ changes only the
  transporter, and $y=xr$ leaves the cocycle itself unchanged.
* `ReconstructionStatement` characterizes ambient neutrality of each
  centralizer cocycle $z$ by existence of $x$ with $z_\sigma=x\sigma(x)^{-1}$.
  For **each** such $x$, the equality $x=z_\sigma\sigma(x)$ forces
  $p_x=p_{\sigma(x)}$. The reconstructed transporter gives back $z$ on
  the nose.
* `ParametrizationStatement` specifies the value of the equivalence on all
  `rationalClass x`, including the neutral value at `identity`. Every point
  in the orbit has a transporter. The change and reconstruction formulas
  explain descent and surjectivity. For injectivity, equality of classes
  yields $z_y=z_{a^{-1}x}$ for some $a\in C$. Thus $(a^{-1}x)^{-1}y$ is
  fixed and conjugates $p_x$ to $p_y$.

## Continuity and comparison with base change

`H1` is algebraic. For profinite $\Gamma$ acting on discrete geometric
points, one must have continuous actions, equivalently open point
stabilizers. For $G$ this is the hypothesis of `Datum.locallyConstant`
expressed as locally constant orbit maps. On $X$ it follows here from
$\delta$ being fixed and the equivariant left chart. The centralizer inherits
this property. The lemma composes the orbit map of $x$ with
$g\mapsto xg^{-1}$, giving local constancy of the transporter values in
$G$ and hence in the discrete subgroup $C$. All representatives of a class
in the kernel have this form by the ambient coboundary condition. The same
cochains witness equivalence for continuous cocycles. Thus restricting to
continuous cocycles preserves this kernel, without requiring every abstract
cocycle in either ambient cohomology set to be continuous.

In `Langlands.BaseChange.Unitary.SimilitudeRationalClasses`,
`IsSimilitudeStabilizerInvariant` uses $h^{-1}y_R\theta_R(h)=z_R$ with
$h\rho(h)^{-1}$ identified by a conjugator with a centralizer value from a
norm lift $b\rho(b)^{-1}$. This is the same orientation. The commutative
norm resolution in `SimilitudeTorusCohomology` likewise uses $x/\sigma(x)$.
The abstract kernel retains the ambient neutrality condition and supplies
neither the norm resolution nor arithmetic vanishing or counting results.

## Specializations

`ordinary` uses `TwistedSpace.ordinary` and gives $x^{-1}\delta x$ in $G$.
`ofAut` uses $G\theta$ and gives $x^{-1}\delta\theta(x)$. In `glDatum`, take
$G=\mathrm{GL}_n(L)$, act entrywise by $\operatorname{Aut}_F(L)$ and require
$\theta$ to commute with this action. For the geometric case take $L=\bar F$
in characteristic zero. The centralizer equation is
$\delta\theta(c)=c\delta$, and the rationality test fixes every entry of
$\delta$. The twist is supplied as a multiplicative equivalence. For a
conjugate inverse-transpose formula, the coefficient involution and the
matrix implementing the conjugation must give the indicated equivariance
for the chosen Galois action.

These Lean terms specialize the bijection conditionally on the general
statement.

```lean
open Langlands Langlands.Endoscopy.TwistedConjugacy Langlands.BaseChange
universe u v

example {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    [MulDistribMulAction Γ G] (δ : G) (hδ : ∀ σ : Γ, σ • δ = δ)
    (h : ParametrizationStatement.{u,v,v}) :
    let D := ordinary Γ δ hδ
    ∃ e : D.RationalClasses ≃ D.Kernel,
      ∀ x : D.Transporter, e (D.rationalClass x) = D.invariant x :=
  (h (ordinary Γ δ hδ)).imp fun _ he => he.1

example {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L] {n : ℕ}
    (θ : GeneralLinear n L ≃* GeneralLinear n L)
    (comm : ∀ (σ : L ≃ₐ[F] L) g, entrywiseAut σ n (θ g) = θ (entrywiseAut σ n g))
    (δ : GeneralLinear n L) (hδ : ∀ σ : L ≃ₐ[F] L, entrywiseAut σ n δ = δ)
    (h : ParametrizationStatement.{v,v,v}) :
    letI := matrixAction F L n
    let D := glDatum θ comm δ hδ
    ∃ e : D.RationalClasses ≃ D.Kernel,
      ∀ x : D.Transporter, e (D.rationalClass x) = D.invariant x := by
  let _ := matrixAction F L n
  obtain ⟨e, he, _⟩ := h (glDatum θ comm δ hδ)
  exact ⟨e, he⟩
```

For a direct check, `trivial_invariant` uses `trivialAction` on any group
and ordinary conjugacy. Every $x$ is a transporter, and $x x^{-1}=1$ makes
its invariant the neutral kernel element. In this example the rational
orbit quotient has a single class since all of $G$ is fixed.
