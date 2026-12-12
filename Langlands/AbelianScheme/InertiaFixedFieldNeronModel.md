# Néron models over the inertia fixed field

Let \(K\) be a nonarchimedean local field, \(\Omega\) a chosen separable
closure, and \(E=\Omega^I\) its fixed field under inertia.
`NeronModel.inertiaFixedFieldBaseChange` constructs the Néron model
over the valuation ring of \(E\) of an abelian variety base changed
from \(K\), given its Néron model over the valuation ring of \(K\).
The group scheme of the new model is the base change of the original
group scheme.

The strict-trait arithmetic identifies the maximal ideal with the
extension of the base maximal ideal. The residue field extension is
algebraic over a finite field and hence separable.
`neronModelRamificationIndexOneBaseChange` then provides the Néron
model properties. The commutative square of generic points identifies
the new generic fibre with the abelian variety over \(E\) by base
change of the old generic-fibre isomorphism.
