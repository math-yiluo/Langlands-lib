# The root subgroup over a twisted quotient

`Langlands.Ngo.cameralTwistedRoot` proves `Langlands.Ngo.CameralTwistedRootStatement`. Given a model $F$ of the twisted fixed functor, it constructs an open commutative subgroup affine over the twisted quotient. For every compatible auxiliary torsor, the induced evaluation is injective and its image consists exactly of the root families.

The source is Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), [doi:10.1007/s10240-010-0026-7](https://doi.org/10.1007/s10240-010-0026-7), Lemma 2.4.4, Definition 2.4.5 and Lemma 2.4.6, printed pp. 35–36. The proof uses the split open subgroup and descends its geometric test. The value-one condition on reflection-fixed lifts agrees with exclusion of $-1$ by the split `Cameral.mem_rootPoints_iff` in good characteristic.

## From a framed section to a split chart

Take the split fixed model $M$ from `Cameral.fixedModel` and a split root model $N$ inside $M$ from `cameralRootOpen`. The hypotheses on the root datum and characteristic enter here. On an affine test $T$ with a section of the outer torsor, consider a section $x$ of $F$ over a cameral parameter. The frame gives a map from $T$ to the split quotient. Applying `FixedChart.equiv` to the evaluation of $x$ gives a point of $M$ over the algebra of global sections of $T$. This defines a morphism $z\colon T\to M$ by `RootModel.chartMap`.

The lemma `eval_res` checks that restricting the family is evaluation of the restricted section. Its proof compares the two ways of composing the parameter maps and uses `eval_relabel` for associativity. For a geometric point $p$ of $T$, `RootDescent.criterion` tests the pulled-back section at every further geometric point. By `mem_iff_at` this is membership in the root families on the spectrum of the field. `FixedChart.mem_rootFamilies_iff_rootPoints` translates that membership into the split root condition, and `FixedChart.equiv_naturality` identifies the split point with restriction of the one defining $z$. Finally `RootModel.mem_map_iff` gives exactly $z(p)\in N$. Thus `local_open` realizes the criterion by pulling $N\hookrightarrow M$ back along $z$. This immersion is affine since both split models are affine.

## Global construction

`RootDescent.of_split` takes a framed affine étale cover of the underlying scheme of $F$. The map of each chart into $F$ is itself the section used above. The common geometric test allows `RootDescent.descend` to glue these open subsets and descend affineness of the inclusion. `RootDescent.subgroup` then gives the group structure and the image assertion on every test, using independence of the auxiliary frames. Composition with the affine morphism from $F$ to the twisted quotient proves the required relative affineness.
