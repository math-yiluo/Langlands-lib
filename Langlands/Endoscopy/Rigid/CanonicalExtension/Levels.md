# The finite levels `u_{E/F,n}`

Elementary facts about the finite levels `u_{E/F,n}` of Kaletha's group `u` (T. Kaletha,
*Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.1, printed
pp. 569–571; source id `kaletha-rigid-inner-forms-2016`). The objects are those of
`Langlands.Endoscopy.Rigid.Gerbe`: a level `i : Level F K` is an open normal subgroup
`N = Gal(K/E)` of `Γ = Gal(K/F)` with an order `n`, `levelR i` is
`R_{E/F}[n](K) = Maps(Γ_{E/F}, μ_n(K))`, `LevelU i` is `u_{E/F,n}(K)`, the quotient of
`levelR i` by the diagonal `μ_n(K)`, and `transitionU` is the transition map
`u_{E'/F,m} → u_{E/F,n}` for `(E/F, n) ≤ (E'/F, m)`, induced by Kaletha's map (3.2)
`(p f)(a) = ∏_{b ↦ a} f(b)^{m/n}`.

The inverse-system identities of the transition maps (`transitionU_refl`, `transitionU_comp`),
their surjectivity over an algebraically closed `K` (`transitionU_surjective`) and the
finiteness of the levels are not proved here: they are imported from the Library modules
`Langlands.Endoscopy.Rigid.LevelTransition` and `Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof`.

## Contents

- `LevelTransition` supplies reflexivity and transitivity via `Level.le_refl` and
  `Level.refinement_trans`.
- `levelCharacter_mk`, `levelCharacter_mul`, `levelCharacter_smul_eq_map`: the characters
  `a · N_{E/F}` of `u_{E/F,n}` (`n ∣ a [E : F]`) depend only on `a`, are multiplicative in
  `a`, and are Galois equivariant.
- `dvd_transition`, `levelCharacter_transitionU_mul`: for `i = (E/F, n) ≤ j = (E'/F, m)` the
  character `a · N_{E/F}` of `u_{E/F,n}` pulls back along the transition map to the character
  `a (m/n) · N_{E'/F}` of `u_{E'/F,m}`. This is the compatibility of the characters used in
  Kaletha §3.1 to identify `X^*(u)` with the colimit of the `X^*(u_{E/F,n})`.
- `isOpen_stabilizer`, `isLocallyConstant_smul`: the Galois action on `u_{E/F,n}(K)` is
  smooth. The stabilizer of a point contains `Gal(K/E)` intersected with the stabilizers of the
  finitely many roots of unity among its values.
