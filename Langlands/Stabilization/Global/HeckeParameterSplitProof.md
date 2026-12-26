# Proof of the proper terms of the twisted comparison for a nonsimple parameter

`heckeParameterSplit` proves [HeckeParameterSplitStatement](HeckeParameterSplit.md). The statement belongs to the preliminary comparison of Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 144–145, and of Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 92–94: when the parameter $\psi$ has a number of blocks different from one, the main discrete term on the fibre of $(t(\psi), c(\psi))$ vanishes, and the invariant contribution is the proper remainder. The Lean proof applies two premises of the target, `HeckeCorollaryStatement` (module `HeckeCorollary`) and `HeckeSplitStatement` (module `HeckeSplit`), to the other nine premises, and combines them with two theorems proved in the module `HeckeParameterSplit` itself, `HeckeStage.eventually_atLevel` and `HeckeLevi.properOnly_of_comparison`. It is a formal deduction: it does not follow a printed argument and has no analytic content of its own.

## The common expansions

Fix the eleven premises, a parameter `P : HeckeParameter Z K A N`, a system `B : HeckeSystem Z E` and data `I`, `R`, `L` with `hB : B.Stabilizes I R L`. Apply `HeckeCorollaryStatement` to `HeckeLevelsStatement`, `HeckeDescentStatement`, `HeckeTermStatement`, `HeckeSumStatement` and `HeckeComparisonStatement`, and then to `P`. The result is a conjunction of three parts:

* the first part says that $t(\psi)\ge 0$ for every parameter $\psi$;
* the second part, applied to `B`, `I`, `R`, `L` and `hB`, gives `C`, `R'`, `C'` with `hE : B.Expansions I R L C R' C'`, `hS : B.Specializes P id C C'` and a statement about `P.Single`, which the proof discards;
* the third part, on other stages, is not used.

The witnesses of the target are these `C`, `R'`, `C'`, with `hE` and `hS` as its first two conjuncts.

## Cofinal levels carrying the test

Now fix `D`, `κ`, `H : HeckeLevi Z D κ` with the finiteness instances, a parameter $\psi$, `hs : P.SeparatesBlocks`, `hn : ψ.val.val.card ≠ 1`, a condition `Q`, the frequent hypothesis `hQ` and a global test `f`. The theorem `HeckeStage.eventually_atLevel`, applied to `Z`, `HeckeLevelsStatement` and `f`, says that for all sufficiently large finite sets `V` of finite places there is `fV : Z.Level V` with `includeLevel fV = f`. `Filter.Frequently.and_eventually` combines it with `hQ`, and `Filter.Frequently.mono` reduces the target to one level: given `V`, joint data `J : HeckeJoint Z V` with `Q V J`, `hA : H.AtRadius J (P.t ψ) (I (P.t ψ))`, `hd : H.DiscreteBlocks P J`, and a test `fV` with `includeLevel fV = f`, produce `H.ProperOnly P J B C C' ψ fV`. The conclusion at `V` is then witnessed by `fV`, `J`, the equation `includeLevel fV = f`, the condition `Q V J` and this `ProperOnly`.

## The comparison at one level

Write $t = t(\psi)$, so that $t \ge 0$ by the first part of the corollary. Apply `HeckeSplitStatement` to `FixedRadiusStatement`, `HeckeJointStatement`, `HeckeOrdinaryStatement`, `HeckeLevelsStatement` and `HeckeDiscreteStatement`, then to the stage `Z`, the datum `H`, the level `V`, the joint data `J`, the radius $t$, the form `I t`, the level parts `R t` and the class parts `C t`. Its three hypotheses are

* `hA`, the fixed-radius input at $t$;
* `ExpandsAt Z.V (I t) (R t)`, the field `trace` of `hB` at $t\ge 0$;
* `Expands Z.V (I t) (R t) (C t)`, the field `trace` of `hE` at $t\ge 0$.

With the identity class map `id` and the class $c(\psi)$, its first conjunct is the comparison `H.Comparison J id t (P.c ψ) (C t) M` on the fibre `J.fibre (id ∘ classOf) t (P.c ψ)`, where `M` sends a level test `g` to the sum of `H.main J g` over that fibre. This is exactly the hypothesis `hc` of `HeckeLevi.properOnly_of_comparison`.

## Conclusion

`HeckeLevi.properOnly_of_comparison`, applied to `B`, `C`, `C'`, `hS`, $\psi$, `hs`, `hd`, `hn`, the comparison and `fV`, gives `H.ProperOnly P J B C C' ψ fV`. In that theorem `main_sum_zero` makes the main sum on the fibre vanish, because `hs` and `hd` leave no selected part over $c(\psi)$ when $\psi$ is nonsimple. The identity `Z.component id (C t) (P.c ψ) (includeLevel fV) = M fV + H.remainder …` of the comparison then equates the invariant contribution `P.form id C ψ (includeLevel fV)`, which is this component by definition, with the proper remainder. Finally the field `level` of `hS`, at `J.good : Z.V ⊆ V`, equates the remainder with the weighted stable sum on every family of tests matching `fV`.
