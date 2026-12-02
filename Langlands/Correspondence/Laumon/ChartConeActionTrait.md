# Arithmetic exchange on a strict chart

Fix a strict chart `f : X ⟶ Spec A` with base map `ι : A →+* endStrictRing k`
and a commutative condensed coefficient ring `Λ`. For `σ` in
`Gal(endGenericClosure k/endField k)` with `(strictRingGalois σ).comp ι = ι`,
`chartExchange` specializes `genExchange` to the commuting squares of
`traitNearbyModelGalois`. Its first vertex gives the derived pullback
comparison for the square on the special fibre. With
`h : StrictTraitGenericPointsWeaklyEtaleStatement`, the geometric generic
projection of the model is weakly étale, so the second vertex is computed
by `genExchange_hom₂`. The lemma `traitPullbackExchange_eq` identifies that
formula with `NearbyCyclesModel.Hom.pullbackExchange`. The specialization
model uses the same map for its generic projection and its generic inclusion.
The relevant pullback comparisons are related by transposing the square.

`chartAct Λ f B σ hσ` is the third component of the exchange at the
pullback `B^nr` of `B` from `X`, followed by the cone functor applied to the
inverse of the pullback composition comparison for the projection
`X^nr ⟶ X`. It is a map `L(s_σ)^* Φ'(B^nr) ⟶ Φ'(B^nr)`, where `s_σ`
is the arithmetic map of the special fibre and `Φ'` is the third-vertex
functor of the derived cone.

`chartAct_mul` uses the pasting law for the exchange of cone triangles.
The Galois maps on the total space, special fibre and generic fibre compose,
and the comparison with the projection to `X` satisfies the associativity
identity for derived pullbacks. These two equalities give the multiplication
law by `FunctorialCone.exchange_hom₃_comp`. The variant `chartAct_mul_of_eq`
permits any `τ` equal to `σ * σ'`. The naturality lemma `chartAct_naturality`
uses the naturality of the exchange and of the projection comparison.
