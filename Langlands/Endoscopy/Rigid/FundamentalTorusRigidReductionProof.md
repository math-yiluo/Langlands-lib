# Kaletha's Corollary 3.7(2) from Kottwitz's Lemma 10.2

Sources: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Proposition 3.6 and Corollary 3.7(2); R. Kottwitz,
*Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986) (source id
`kottwitz-1986-elliptic-singular-terms`), Lemma 10.2.

`fundamentalTorusRigidReduction` proves `FundamentalTorusRigidReductionStatement`
(`Langlands.Endoscopy.Rigid.FundamentalTorusStatement`): `FundamentalTorusH1SurjectiveStatement`
(Kottwitz's Lemma 10.2 for `Ḡ = G/Z`) implies `FundamentalTorusRigidSurjectiveStatement`
(Kaletha's Corollary 3.7(2) in existence form). Kaletha derives Corollary 3.7(2) from Kottwitz's
lemma through Proposition 3.6. The Lean proof does the same: it uses the surjectivity of
`H¹(u → W, Z_S → S) → H¹(Γ, S̄)` (the first conjunct of `QuotientMapStatement`, proved as
`quotientMapStatement`) and then twists by `Z`.

## `FundamentalTorusRigidReduction.surjective_schemeMap`

Hypotheses: `F` carries a local invariant (`IsLocalInvariant`), `K` is a separable closure of `F`,
and `W` is the canonical extension. `[Z → G]` is a valid `ReductiveObject` with quotient
`q : G → Ḡ`, and `[Z_S → S]` is a valid `TorusObject` with quotient `q_S : S → S̄`. The maps
`f : S → G`, `f̄ : S̄ → Ḡ` and `g : Z_S → Z` satisfy `z_S ≫ f = g ≫ z` and `q_S ≫ f̄ = f ≫ q`, and
`g` is an isomorphism. If `f̄` induces a surjection on the locally constant classes of
`H¹(Γ, S̄(K)) → H¹(Γ, Ḡ(K))`, then `schemeMap W T.z X.z f g hz` is surjective. The proof:

1. Take a rigid cocycle `c` of `W` in `G(K)`. `IsCanonical` provides a continuous section `s` of
   `W → Γ`, so `c₀(σ) = q(c(s(σ)))` is a locally constant cocycle of `Γ` in `Ḡ(K)`. Its value
   does not depend on the section (`quotient_cocycle_congr`).
2. The hypothesis gives a locally constant class `b` of `H¹(Γ, S̄(K))` with `f̄_*(b) = [c₀]`.
   The first conjunct of `quotientMapStatement` for `[Z_S → S]` gives a rigid cocycle `y` of `W`
   in `S(K)` whose image in `H¹(Γ, S̄(K))` is `b`. (`IsCentral T.z` holds because `S(K)`-valued
   points commute.) Comparing the two cocycles of `Γ` in `Ḡ(K)` gives `k̄ ∈ Ḡ(K)`; write it
   `k̄ = q(k)` with `k ∈ G(K)` (`hX.surjective`). Since `q ∘ f = f̄ ∘ q_S`, this yields
   `q(c(w)) = q(β(w))` with `β(w) = k⁻¹ f(y(w)) w(k)`.
3. Write `c(w) = β(w) e(w)`. Then `q(e(w)) = 1`, so `e(w) ∈ Z(K)` (`hX.ker`), and `e(w)` is
   central (`pointSubgroup_le_center`). `β` is a cocycle, being the twist of `f ∘ y` by `k`. With
   the centrality of `e`, this makes `e` a cocycle.
4. Since `g` is an isomorphism and `z` is a monomorphism, `t ↦ f(z_S(t)) = z(g(t))` is an
   injective map `Z_S(K) → G(K)` whose image is `Z(K)`. So `e = f ∘ z_S ∘ d` for a unique
   `d : W → Z_S(K)`. By injectivity `d` is a cocycle, and it is locally constant
   (`IsLocallyConstant.desc`, using `QuotientMap.smul_isLocallyConstant` for `w ↦ w(k)`).
5. `y_S(w) = y(w) z_S(d(w))` is a cocycle of `W` in the commutative group `S(K)`. It is rigid:
   from `c|_u = ψ ∘ levelProj i` and the surjectivity of `levelProj i`
   (`levelProjSurjective`), `ψ` takes values in `Z(K)`. Hence `ψ_S = z_S ∘ g⁻¹ ∘ z⁻¹ ∘ ψ` is a
   homomorphism `u_{E/F,n}(K) → S(K)` with values in `Z_S(K)`. For `x ∈ u(K)`, `y(x)` lies in
   `Z_S(K)`, so `f(y(x))` is central, `β(x) = f(y(x))` and `f(y_S(x)) = β(x) e(x) = c(x)`.
   Injectivity of `f ∘ z_S` then gives `y_S(x) = ψ_S(levelProj i x)`.
6. Finally `f(y_S(w)) = f(y(w)) e(w)`, and `c(w) = k⁻¹ f(y(w)) w(k) e(w) = k⁻¹ f(y_S(w)) w(k)`
   because `e(w)` is central. So the class of `c` is the image of the class of `y_S`.

## The theorem

From `IsLocalInvariant F K inv` the proof extracts the field hypothesis of
`FundamentalTorusH1SurjectiveStatement`: either a nonarchimedean local field of characteristic
`0`, or `F ≅ ℝ` or `F ≅ ℂ`. That statement then gives `[Z_S → S]`, `f`, `f̄`, `g` with
`IsMaximalTorus f`, `IsIso g` and the surjectivity on Galois cohomology, and
`surjective_schemeMap` turns the last of these into the surjectivity of `schemeMap`.
