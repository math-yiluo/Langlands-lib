# Unramified character lines on the completed ends

Fix a finite field `k` and a prime `ℓ`, and write `X = LaurentSeries k`
with its separable closure `SeparableClosure X`. For a continuous
unramified `ℓ`-adic character `χ` of the absolute Galois group of `X`,
the module `Langlands.Correspondence.Laumon.UnramifiedLines` defines
the lisse line `unramifiedLine k ℓ χ` on `Spec k`.

## Declarations

`completedUnramifiedLine k ℓ χ e` pulls this line back to the henselian
end `e` along `puncturedEndToBase k e` and then to `Spec X` by
`endCompletionLisseFunctor`.
`completedUnramifiedLinePullbackIso` identifies it with the single
pullback along the composite map `Spec X → Spec k`, by the composition
isomorphism of adic pullbacks.

`completedUnramifiedLine_rank_monodromy` states that the completed line
has rank one and that every `g` in the absolute Galois group of `X` acts
on its stalk at the specified geometric point by the scalar `χ g`.

`completedUnramifiedLineTensorEquiv` is an invertible intertwiner from
the monodromy of the tensor product of a lisse sheaf `G` on `Spec X`
with the completed line to the twist by `χ` of the monodromy of `G`.
`simple_fieldLisseTensor_completedUnramifiedLine_iff` states that this
tensor product is simple exactly when `G` is.

## Proofs

The theorem `unramifiedLineMonodromy_of_comparisons` is applied to the
theorems `finiteEtaleFieldMonodromy` and
`henselianCompletionRamification`. It gives rank one for the line on
`Spec k` and the action of `completionRestriction k g` by `χ g` on the
stalk of the henselian pullback. The field stalk base change
`fieldMonodromyBaseChange` along an embedding of `AlgebraicClosure k`
into `endGenericClosure k` carries the rank to the henselian pullback,
and `rank_endCompletionLisseFunctor_obj` carries it to the completed
line. The intertwiner `endCompletionMonodromyEquiv` transports the
scalar action from the henselian stalk, taken at the restricted Galois
element, to the completed stalk.

The two tensor declarations apply `fieldMonodromyTensorLineEquiv` and
`simple_fieldLisseTensor_iff` to this rank and scalar action.

## Sources

Laumon (1987), `laumon-1987-fourier-weil`, (2.1.5), p. 154, describes
the modules with trivial inertia action as the geometrically constant
ones. Henniart (1988), `henniart-1988-numerical`, §4.3, p. 510, twists
both sides of the numerical Fourier bijection by unramified characters.
The same line on `Spec k` serves both ends. The construction is derived
from these Library comparisons and is not stated in this form in the
sources.
