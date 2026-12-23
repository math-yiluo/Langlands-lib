# Proper endoscopic sums on a fixed adelic test

Arthur's *A stable trace formula I*, §7, (7.11) sums contributions of
proper elliptic data. To decompose this expression by infinitesimal
character as in *A stable trace formula III*, §4, pp. 44–45, it is useful
to bound the contributing classes independently of the parameter.

For each test `x`, `Diagram.active` consists of the proper classes where
`x` has nonzero image in the transfer quotient. The assumed support bound
of `Diagram` puts their underlying classes in the image of the data
unramified outside one admissible set. `finite_transfer` uses the finiteness
hypothesis there and injectivity of the inclusion of proper classes.

`combine` evaluates linear forms on the chosen representatives and sums
with the elliptic weights. The linear lift of transfer sends a zero quotient
class to zero. Therefore every term outside `active` vanishes, whatever the
linear forms. The sum is pointwise summable, so linearity follows by
termwise addition and scalar multiplication. `combine_apply` rewrites the
value as a sum over the finite set, and `proper_eq_combine` identifies the
proper part in `DiscreteInduction` by taking the recursively defined forms
at their translated radii.

`combine_hasSum` and `tendsto_combine` apply the finite sum rules for
summation and convergence to these evaluations. Both fix the source test
throughout. Evaluating on arbitrary representatives of the same transfer
class would additionally require the corresponding kernel vanishing.
