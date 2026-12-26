# Orbital expansions and local slices for induction in stages

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1, pp. 119–120, defines induction by the constant term. The equisingular
comparison in II.1.2, pp. 185–186, and the induction of II.1.7, pp. 199–203,
motivate the two comparisons here. The following reduction to normalized
point integrals is internal. It concerns a row of `LeviRootCoordinates`
for an invariant cut and uses the fixed Haar frames of `ConstantTermRows`.

## Induction in stages

`InvariantCut.InductionRows` specifies constant terms from each ambient test
space $A_R$ to the base test space $A$. Their transposes on quotient tests
are the given maps $i_R$ on distributions. For an intermediate Levi $L$,
`Stages` also specifies constant terms from $A_R$ to $A_L$ for $L\le R$.
The direct and iterated test maps have equal orbital evaluations on the
dense regular set for $R$. For a translation in the split center of $L$,
its test action followed by the constant term to $A$ agrees on the dense
regular set for $L$ with the opposite order using the mapped translation.
The map of tori is given by the matrix in the two integral bases.

Suppose $\gamma$ belongs to the geometric dual at a class $x$. By localization,
$i_L\gamma$ belongs to the dual at the corresponding class for $L$. Assume
unitarity of the orbital character and `HasValues` there for a set $U$. This
requires a descending orbit measure at each point with trivial stabilizer
character, with all represented distributions in $U$. For a locally compact
totally disconnected Hausdorff class space, `OrbitalSpace.expansion` uses
`valueCoverage` and `geometricAt_le_span` to extract an expression

$$i_L\gamma=\sum_{j\in\mathrm{Fin}(n)} d_j\eta_j,\qquad \eta_j\in U.$$

The proof reindexes a finite spanning sum. `exists_center` combines this
expression with transitivity and commutation on the quotient from
`ConstantTermRows`. It constructs `CenterInduction` and identifies its
translation and induction maps on $L\le R$ with the specified ones.

## Two uses of the translated classes

`OrbitalTranslation.Motion` records a continuous family of left translations
on a topological twisted space, the pullback formula on an injective chart of
locally constant compactly supported tests, and a jointly continuous motion
of class labels compatible with the orbital indices. Write $x_i$ for the
translated label and $\gamma_i$ for the translated distribution.

* `pair_shift` uses `onDist_local` to localize $\gamma_i$ at $x_i$. Suppose
  `HasValues` holds there for those $\delta$ whose pair $(i_R\delta,i_B\delta)$
  belongs to `orbitRows` for $B,H,R$. With the same topological and unitarity
  assumptions on the source, the pair for $\gamma_i$ belongs to the span of
  these rows. `pair` applies the product of the two linear maps to a single
  expansion, preserving common coefficients.
* `sliced` assumes `LeviSlices.UnitData` at the image of $x_i$ for $R$, with
  unitary orbital character and the above topological assumptions on the
  class space for $R$. `orbitValues` converts the point formulas on nearby
  fibers to geometric spanning. `ConstantTermRows.sliced` then supplies
  `SlicedFamily` for $b\mapsto i_R\gamma_b$ at $i$, including local constancy
  on each quotient test.

The orbit measures, parabolic face formulas for the pairs, properness and
point integrals in the slice data are inputs. These constructions do not
establish the limit formula for a weighted unit integral.
