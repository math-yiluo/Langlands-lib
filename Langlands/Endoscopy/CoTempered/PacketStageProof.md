# Proof of the packet realization of a stage of the maximal reduction

`Langlands.Endoscopy.CoTempered.packetStage` proves
[`PacketStageStatement`](PacketStage.md) at all universe levels, with no
hypotheses beyond those of the statement. The statement specializes the
reduction of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining
relations and co-tempered A-packets*, §§1.10 and 6.2. The proof is mostly
unfolding: the stage `LiftData.stage` of the statement module is built from the
finite normalizer of `NormalizerGroup`, the given action and the given
splitting. Each conclusion then reduces to a lemma about these objects or holds
by definition.
All declarations below except `packetStage` are in the namespace
`PacketCoordinates`.

## Existence of an action

`nonempty_action` takes the three parts of `Normalized R p` at every class $c$
in residual support. These are `NormalizedUnit`, a natural and composable family
`Translates`, and `ExtensionMultiplicative`. It builds an `Action` from three
fields.

- `smooth`: `smooth_inducing` shows that the Levi representation inflated to
  the parabolic, `(R.linear.inducing p c).comp (R.model p).project`, is smooth.
  The finite external tensor product of the general linear models is smooth by
  `FiniteTensor.isSmooth_external`, since each model is a smooth
  representation. Its binary external tensor product with the model of $c$ on
  the residual group is smooth by `Plancherel.isSmooth_binaryExternal`.
  Composition with the continuous projection `(R.model p).project` keeps it
  smooth by `Langlands.isSmooth_comp`.
- `act`: the homomorphism
  `PacketTable.Transfers.Operators.action : p.Normalizer →* Module.End ℂ (R.Space p c)`
  of `Classification.MultiplicativeActionProof`, sending a normalizer element
  to its paired operator `pairedOp`.
- `agree`: `selfMap_eq_pairedOp`, which says that the self-intertwiner of a word
  is the paired operator of its class `p.word z`. It holds by definition.

## Generation

`stage_generated`. The residual generators of the stage are
`b ↦ p.residualGen (ofAdd b)`, the permutation generators are
`σ ↦ p.permGen ⟨σ, _⟩`, and the reflections are `p.reflGen`. The first two maps
differ from `p.residualGen` and `p.permGen` only by the bijections
`Multiplicative.ofAdd` and the identification of the subtype with
`p.blockStabilizer`. So the three ranges are those of `p.residualGen`,
`p.permGen` and `p.reflGen`, and `p.closure_generators` says that their union
generates `p.Normalizer`.

## Residual data

Assume `ResidualScalars R p`. `stageResidual` builds `Presentation.Residual` with
the involution `J.epsilon` of the `LiftData` at every class. Its `square` and
`outside` fields are `J.square` and `J.outside`. The lift `Presentation.lift`
of the stage and the shift `LiftData.shift` are the same function of $b$:
$\varepsilon$ on the outer component and $1$ otherwise. The two remaining fields
come from the identities at a residual generator
`p.residualGen (ofAdd b) = (ofAdd b, 1)`.

- `raw_residualGen`: the raw factor at this generator is
  $g \mapsto \rho(e^{-1})\,(R_P(1)f)(g)$, where $e$ is the shift of $b$. By
  `NormalizedUnit` this equals $\rho(e^{-1})\,f(g)$, which is the field
  `standard`.
- `extension_residualGen`: the extension factor at this generator is
  $v \mapsto E(1, b)\,\rho(e)\,v$, where $E(1, b)$ is the extension
  `R.extension p 1 b c`. For a residual occurrence $d$ with class $c$, write
  $\chi_d$ for its pairing `(B.packet p.residual).pairing d`. The extension
  formula `ResidualScalars` at the identity Weyl element gives
  $E(1, b)\,w = \chi_d(b)\,w$. So the factor equals
  $\chi_d(b)\,\rho(e)\,v$, which is the field `extend`.

Here only `NormalizedUnit` is taken from `Normalized`.

## Permutations with at most one block

`stage_perm`. If `p.t ≤ 1`, then `Fin p.t` has at most one element, so every
permutation of it is the identity. The permutation generator is then
`p.permGen 1 = 1`.

## The tower model

`stageModel` builds a `TowerModel` for the stage. Every identification in it is
an identity. The two levels of the stage are the rows `L.level` and `M.level`.
They use the group of points, the packet occurrences, the parameter components
and the pairings of the table themselves. So the group equivalence is
`ContinuousMulEquiv.refl`, the occurrence equivalences are `Equiv.refl`, and the
component equivalences are `AddEquiv.refl`. For the induced occurrences of the
stage this uses the fact that `counts` changes only the type of labels. Its
occurrences are definitionally those of the counts `N`. The fields `inducing`,
`lower` and `upper` then hold by definition. The other fields are as follows.

- `restrict`: the component inclusion of the stage is `p.blockInclusion`, and
  `BlockInclusion.inclusion_mkQ` evaluates it on the class of a representative
  $s$ as the class of `BlockProjection.pad p.keep s`.
- `word`: the word map is `p.word`. Then `component` is
  `PacketTable.Presentation.componentHom_word`. The component map of the stage
  is `p.componentHom`, and its value at `p.word z` is the class of
  `p.component z`.
- `models`: for each occurrence the equivalence of `MatchesInduction` is
  `Representation.Equiv.refl`. The normalized induction `Action.ind` of the
  stage is definitionally `R.ind p c`, since it inflates the same Levi
  representation with the same half modulus. The inclusions of the stage are
  those of the splitting `S`, so the range condition holds by definition. The
  operator condition is the field `agree` of the action, applied to the section.

## The reflection with one block

`word_flipAll`. If `p.t = 1`, then the word `p.flipAll` has residual part
`mkQ 0 = 0`, sign vector the constant function $1$, and identity permutation.
Its class `p.word p.flipAll` is therefore `(1, ⟨fun _ => 1, 1, _⟩)`. The
reflection `p.reflGen j` is `(1, ⟨Pi.single j 1, 1, _⟩)`. The two sign vectors
agree, since $j$ is the only element of `Fin p.t`. The two Weyl elements are
equal by `Weyl.ext`.

## Assembly

`packetStage` introduces the data, gives `nonempty_action` for the first
conjunct and, for given `A`, `L`, `M`, `T`, `J`, `H`, `N`, `S`, the tuple of
`stage_generated`, `stageResidual`, `stage_perm` and `stageModel`. The model's
word map is `p.word` by definition, and `word_flipAll` gives the reflection
identity.
