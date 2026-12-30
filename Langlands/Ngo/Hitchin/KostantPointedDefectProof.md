# The Picard comparison on the pointed chart of a pinned twist

`kostantPointedDefect` proves `KostantPointedDefectStatement`. It identifies the
value of a pointed normalization stratum with the dimension of a stack kernel.
The last part compares this value with the affine rank of the Picard group of
classes under additional geometric hypotheses.

The source is Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §§3.7.5–3.8.3 (pp. 47–49), Proposition 4.8.2, Lemma 4.8.4
and §§4.9.1–4.9.5 (pp. 68–70), Lemma 5.6.1 and §§5.6.5–5.6.6 (pp. 100–101).
The tangent test and the explicit shift for a framing explain how to apply
the rank comparison to the models in the statement.

## Constructing the chart

`EtaleRightTorsor.finiteFrameCover` represents the splitting torsor. Descent
gives the toral twist, the Weyl action and the twisted group. Using the three
relative vector presentations, `ToralTwist.exists_pinnedPair` applies Chevalley
restriction and the Kostant section. `regularCentralizerComparison` supplies
the homomorphism used by `K.exists_centralizer` for this pair.

`toralTwistLinearization` and `weightedTwist` give a split presentation of the
line twist of the base. The equality `coxeterBound_map` transports good
characteristic to the given root datum. Apply `cameralTwistedComparison` to
the fixed and root models to obtain the evaluation. Its root condition gives
regularity by `cameralRegularEvaluation`. Now `sectionSpace.of_split` represents
the section functor by a quasi-compact scheme locally of finite type. Smoothness
and affineness of the centralizer pass through the line twist by
`Dilation.Equivariant.map_property`.

## One value on the original fibre

For the projective pullback curve, `pointedStratumDefect` gives the cartesian
square of regular bases and a universal cameral normalization. For each mark
and each radicial stratification it gives a numerical label **before** choosing
a lift to the splitting cover. At every scheme point the number is
`deltaAtPoint` at its image in the original regular base. Each lift gives a
unique monodromy labelling. For a geometric point over $\Omega$, write $b_0$
for its projection to that original base. The label is then
$n=\Delta_0(\Omega,b_0)$ for the original `cameralDelta`.

The helper `kostantRegularMark` projects the marked point of the split
component to the curve over $\Omega$. Its first projection is the identity,
so the two pullback projections identify it with the graph of a mark. The
cameral square identifies evaluation there with the image of the projected
toral lift. The range condition on that image gives regularity of the mark.

For this component, the adapted frames, restriction of units and choice of
cocharacter basis specify the fixed map $j$. The proof retains the disc
comparison, `globalDefect` equality and product from `pointedStratumDefect`
for this very map. The stack kernel remembers a trivialization of the
extended torsor. Its smooth representative is isomorphic to the product of
the local kernels $Q_i$ on the finite discriminant support $T$. On the same
arcs the local Lie defects $\delta_i$, discriminant orders $d_i$ and conductors
$c_i$ satisfy $2\delta_i+c_i=d_i$. Thus

$$
n=\operatorname{globalDefect}(j)=\dim\Bigl(\prod_{i\in T}Q_i\Bigr)
 =\sum_{i\in T}\delta_i,\qquad
2n=\sum_{i\in T}(d_i-c_i)=\#\Phi\,\deg D-\sum_{i\in T}c_i.
$$

Here $\Phi$ indexes all roots. These identities precede any hypothesis on
the fixed subgroup.

## From the fixed subgroup to affine rank

Let $H$ be the second subgroup of the monodromy pair. `fixedTorusTangent`
identifies formal unramifiedness of the fixed subgroup of the torus with
vanishing of the common fixed vectors of the cocharacter matrices over
$\Omega$. If the integral cocharacter invariants vanish, `coinvariantFiniteness`
gives finite coinvariants and hence `fixedTorusTangent` gives finiteness of
the subgroup. In this case `fixedTorusCoinvariants` gives formal
unramifiedness when $|H|$ is a unit in $\Omega$.

Assume directly that the fixed subgroup is finite and formally unramified.
The two parts of `componentFrameLevel` have different uses.

* `RegularFrameModels` applies at **every** regular mark. The marking group
  is smooth of relative dimension $r=\operatorname{rank}_{\mathbb Z}M$.
  For any given unframed and rigidified models, the framing projection
  preserves the abelian rank and changes the affine rank from $d$ to $r+d$.
  The section bound allows `UnframedPicardPremise` alone to give existence
  of both models. This premise concerns smooth representability of the
  fppf sheaf of classes of torsors.
* For `RegularFrameLevel`, the proof uses the adapted evaluation and the
  same restriction of units and basis as above. It supplies `CameralPicardDiscs`
  for $j$ and applies `picardDiscProduct` to $j$ to obtain `HasPicardDiscProduct`.
  In addition to `UnframedPicardPremise`, this step uses
  `NeutralNormPropernessPremise` for properness of the neutral component of
  the Picard model of the normalized comparison group. Rewriting $n$ as
  $\Delta_0(\Omega,b_0)$ now gives, for every $d$, the equivalence of $n=d$
  with `HasPicardAffineRank` at $d$. At each regular mark a single rigidified
  model works for all $d$, detecting $n=d$ by affine rank $r+d$ with the
  abelian rank existentially quantified.
