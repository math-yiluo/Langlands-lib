# Recovering continuous cocycles on finite Galois covers

`LocalCocycleComparisonStatement` is the conjunction of two results. Both use `TwistedConjugacy.Cocycle` on the affine points $G(K)$ of an affine group scheme over a field $F$. Here $K/F$ is any Galois extension and $\Gamma=\operatorname{Gal}(K/F)$ has its Krull topology. The cocycle law is $c(\sigma\tau)=c(\sigma)\sigma(c(\tau))$. Continuity with discrete coefficients means `IsLocallyConstant c.val`.

## Two descriptions of continuity

`ContinuousFiniteRecoveryStatement` gives two equivalences for each such cocycle.

* In the coordinates of `GaloisPointComparison.baseChangeCoeffEquiv` taken backwards, the cocycle on the rational points of the base change satisfies `GroupScheme.IsFiniteGaloisCocycle` exactly when it is locally constant. The finite condition means triviality on the subgroup fixing some finite intermediate extension, together with the cocycle law in these coordinates.
* Equivalently there is a finite Galois intermediate field $E$ and a scheme cocycle $\xi$ on the cover $\operatorname{Spec} E\to\operatorname{Spec} F$. For every $\sigma$, evaluating $\xi$ on $\sigma|_E$ by `GaloisCocycle.value` and extending the point to $K$ gives $c(\sigma)$ itself. Thus the comparison precedes passage to cohomology.

The first equivalence uses the neighbourhood basis at the identity and the cocycle law to propagate local constancy to all cosets. For the second, `GaloisCocycleFiniteRecovery.exists_finite_galois_trivial` enlarges the finite field to a Galois one. `value_mul` and `extend_value` in that namespace describe the recovered points, and `GaloisCocycle.ofValues` realizes finite Galois cocycle values on a scheme cover. In the reverse direction, restriction to a finite Galois extension has open fibres.

## Simply connected groups

`SimplyConnectedH1Statement` specializes to nonarchimedean local $F$ and `GroupScheme.IsSimplyConnected G`, which includes semisimplicity. The statement says that the class of every locally constant cocycle equals `TwistedConjugacy.neutral`. The coefficient extension can in particular be a separable closure. No characteristic hypothesis is imposed.

This is the consequence of the first comparison and `GroupScheme.localSimplyConnectedCocycleVanishing` on finite separable covers. By `GaloisCocycle.isTrivial_iff` the finite values have the form $f\sigma(f)^{-1}$. Extending $f$ to $K$ gives a change of cochain taking $c$ to the unit cocycle since $f^{-1}c(\sigma)\sigma(f)=1$.

## Scope and sources

These are derived statements in the Library's two cocycle models. The module gives their formulations. Although `GroupScheme.IsFiniteGaloisCocycle` comes from `Langlands.GroupScheme.Rational.LocalTorusH1FinitenessStatement`, the finiteness result there uses characteristic zero and an algebraic closure. Neither that finiteness result nor a deduction of torus duality from it is used here.

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.5–1.6.1, pp. 14–15, uses a separable closure and the map to the ambient first cohomology set. The source is `ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

Kottwitz, *Stable trace formula, elliptic singular terms*, §1, Theorem 1.2, pp. 368–370, uses simply connected vanishing in the injectivity argument on p. 370. That section assumes local fields of characteristic zero and uses the vanishing in the $p$-adic case. The broader field range in the second statement comes from the finite-cover theorem in the Library. Further steps, including twisting and surjectivity for reductive groups, are outside these statements. The source is `kottwitz-1986-elliptic-singular-terms`, SHA-256 `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`.
