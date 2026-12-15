# The simultaneous image of twisted transfer

`Langlands.Endoscopy.SimultaneousTransfer` expresses the linear content of
C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), I.4.11(i), printed pp. 95–96 (MW,
`moeglin-waldspurger-2016-twisted-stabilization-1`). It gives four statement
targets. The three formal ones concern quotients, descent and projection.
The analytic one concerns **fixed** data. The file proves the checks of a
finite example and the linearity required by its constructions. It gives no
proof of the four targets.

## Orbital coordinates and descent

For `A : Tests`, write $V$ for `A.Test` and $O_i$ for `A.orbital i`.
`A.kernel` is $\bigcap_i\ker O_i$, `A.Q` is the complex quotient by this
subspace, and `A.classOf` is the quotient map. `A.eval i` lifts $O_i$ through
the quotient by the inclusion of the intersection in the $i$-th kernel.
`QuotientStatement` asks for equality of test classes exactly when all
coordinates agree, and separation of quotient elements by these evaluations.

Each `HaarFrame` trivializes a complex measure line by a linear equivalence
$h$ to $\mathbb C$. Choose $h^{-1}(1)$ to be the fixed Haar measure.
`A.withMeasure f μ` represents $[f]\otimes\mu$ by $h(\mu)[f]$. All orbital
forms, coefficients and constant terms use the chosen measures at both ends.
This implements the fixed-measure convention at the end of I.4.11. The data
do not certify that the lines or their bases arise from Haar measures.

For the specialization of I.2.4–5, pp. 34–39, take the following families.

* On the source use $C_c^\infty(\widetilde G(F))$ with $I^{\widetilde G}(\gamma,\omega,-)$
  for the very regular $\gamma$ of p. 34. This produces $I(\widetilde G(F),\omega)$.
* For each endoscopic datum use an auxiliary realization with the inverse
  $\lambda_1$ transformation law and compact support modulo $C_1(F)$. Use the
  stable sums over rational conjugacy classes at strongly regular semisimple
  points to produce $SI$. Identify this realization with the space obtained by
  gluing the auxiliary data, transporting every map as well.

`Matching.regular` selects the strongly **ambient**-regular points among the
stable indices. For each such $j$, `coeff j` is finitely supported on source
indices. The intended row, after choosing representatives of the matching
rational classes, is

$$
 f\longmapsto d(\theta^*)^{1/2}\sum_{\gamma}
 \Delta_1(j,\gamma)[Z_G(\gamma;F):G_\gamma(F)]^{-1}
 I^{\widetilde G}(\gamma,\omega,f).
$$

Use corresponding centralizer measures as on p. 35. If the fixed source
forms use other measures, include their conversion in the coefficients.
The specialization requires the rows to be expressed in the chosen source
family. `Matching.row` forms this linear combination, including zero for
empty support. `IsTransfer T` equates it with the stable evaluation at $j$ of
$T[f]$ for every test $f$.

`TransferDescentStatement` requests a unique such linear map from two inputs.
`ExistsMatches` gives a target test for each source test satisfying the row
equations. `Determines` says vanishing on the selected stable indices implies
membership in the full stable kernel. This separates the geometric existence
and determination inputs of I.2.4 from the linear argument. Indeed all rows
kill the joint source kernel, and determination makes any two matching
answers equal modulo the target kernel. It also applies to the differences
arising in additivity and homogeneity. No linear selection of representatives
is required.

## The two image assertions

Take the local twisted datum $(G,\widetilde G,\mathbf a)$ of MW with associated
character $\omega$ over a nonarchimedean local field of characteristic zero.
Supply a `Diagram` as follows. `E` represents equivalence classes of elliptic
relevant endoscopic data. `Plus` represents classes of pairs
$(\widetilde M,\mathbf M')$ with elliptic relevant datum for the indicated
Levi space and restricted class. `top` embeds `E` using $\widetilde G$ itself.
Both representative types are assumed finite, so the dependent products
`Extended` and `Elliptic` realize the direct sums. No finiteness restriction
is placed on orbital indices or on the occurrences of Levi subgroups.

Write $S_i$ for `(D.stable i).Q`. Use for `aut i` the image in linear
automorphisms of $S_i$ of the automorphism group of the pair, in particular
$\operatorname{Aut}(\mathbf G')$ on a top coordinate (I.2.6, I.3.2 and
I.4.11). `fixed i` is the common fixed subspace. List all proper Levi
occurrences of each elliptic datum $e$ according to I.3.4, pp. 62–63.
The whole group contributes only its identity relation. `simultaneous`
is $I^\mathcal E_+$, defined by I.4.11 (1)–(3). Its elements satisfy

1. $x_i\in S_i^{\mathrm{Aut}}$ at every extended coordinate.
2. For each `r : Relevant e`, the stable constant term `restrict e r` of
   $x_{\mathrm{top}(e)}$ equals $x_{\mathrm{pair}(e,r)}$. Transport to the
   chosen representative is part of this map. Choices differing by a pair
   automorphism give the same equality against a fixed element.
3. For each `r : Irrelevant e`, `auxRestrict e r` of $x_{\mathrm{top}(e)}$
   vanishes. Its codomain uses an auxiliary stable quotient for the zero test
   of p. 63. There is no corresponding index required in `Plus`.

`projection` restricts `forgetLevis` to this subspace. `projected` is its
range $I^\mathcal E$. `ProjectionInjectiveStatement` assumes `Covered`, meaning
every extended index is a top index or occurs as `pair e r`. This is the
coverage used on p. 95 via I.3.3(3), pp. 61–62. Indeed the second condition
recovers every remaining coordinate from a top coordinate. Verifying coverage
for geometric representatives is separate from this implication.

For the source, `Proper` lists all proper twisted Levi spaces and `constant`
uses $f\mapsto f_{\widetilde M,\omega}$ of I.3.1, pp. 56–57. `cuspidal` is
the intersection of their kernels. `stableCuspidal e` uses both kinds of
proper stable constant term at $e$. `cuspidalTarget` takes the product of
these subspaces intersected with the respective automorphism invariants.

`NonarchimedeanStatement D m` requires a unique linear $T$ matching all
elliptic rows `m` and requires `D.Image T`, namely

$$
 T\text{ injective},\qquad \operatorname{range}T=I^\mathcal E,\qquad
 T(I_{\mathrm{cusp}})=\bigoplus_e SI_{\mathrm{cusp}}(e)^{\operatorname{Aut}(e)}.
$$

Existence and uniqueness package the transfer map of I.2.4 componentwise.
The three conclusions are I.4.11(i). The first image equality entails the
existence of compatible extended coordinates. The map in I.4.11(4), obtained
by transferring source constant terms, is one geometric way to provide them.
The diagram does not assume those lifts or any of the three conclusions.
This predicate must be established for the intended realization. Arbitrary
linear data need not satisfy it. Construction of the field and group data,
comparison of auxiliary spaces, normalization, determination, transfer
existence and the analytic image argument of I.4.12 are outside this file.
The real K-space variant is separate.

## Twisted orbital integrals

`twistedTests B haar V p ν scale h` uses a submodule of functions on a
[twisted space](TwistedSpace.md), points $p_i$ and measures on their full
centralizer left quotients. Its $i$-th form is `scale i` times
`B.orbitalIntegral (p i) (ν i)`. Quotient induction checks pointwise addition
and scalar multiplication of orbit functions. The hypothesis `h` supplies
integrability on every listed orbit for every member of $V$, as required for
additivity of the Bochner integral.

Take `B = TwistedSpace.ofAut θ`, $p_i=\delta$ and the test submodule of
locally constant compactly supported functions. The integrand on the coset
of $x$ is $f(x^{-1}\delta\theta(x))$. For an intrinsic space use
[`TwistedSpace.orbitalIntegral_chart`](TwistedSpaceOrbitalIntegral.md) in a
left chart, with its topological hypotheses and compatible measures. For MW
with $\omega=1$, include $D^{\widetilde G}(\delta)^{1/2}$ in `scale` and
convert from the full centralizer quotient to the connected centralizer
quotient used on p. 34. For equal centralizers and identical measures no
conversion is needed. Otherwise the comparison of quotient measures is a
separate obligation. In particular the inverse index in the matching row
belongs to the convention using connected-centralizer integrals. For general
$\omega$ supply `Tests.orbital` directly with the $\omega(x)$ weight and the
zero convention when $\omega$ is nontrivial on $G_\delta(F)$.

## A shared proper Levi

In `SharedLevi`, the exact specialization is
`NonarchimedeanStatement SharedLevi.diagram SharedLevi.rows`. Every test space
is $\mathbb C^2$, with the single form $(a,b)\mapsto a$ and the identity
measure coordinate on $\mathbb C$. The two elliptic indices are `false` and
`true`. Their images under `some` share the proper Levi `none`. All constant
terms are identities on the same quotient. Automorphism groups are trivial
and there are no irrelevant occurrences. Both cuspidal spaces on the source
and each stable factor therefore reduce to zero.

`covered` splits on the option index. Each row has the single coefficient
one, so `diagonal_transfers` checks the equations for $x\mapsto(x,x)$ by
evaluating a singleton linear combination. `lifts` uses the constant extended
family $x$ and the trivial automorphism action. Conversely the two restrictions
must agree at `none`. `obstruction` applies the descended first-coordinate
form to the resulting equality for $[(0,0)]$ and $[(1,0)]$, forcing
$0=1$. Thus the two entries can occur separately while the indicated pair
fails the simultaneous condition.
