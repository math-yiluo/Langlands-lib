# σ-lifts at a unique place above a finite place

This file compares two kinds of σ-lift. The first is the distributional σ-lift that a global cyclic base change gives at a finite place `v` of `F` with a single place `w` of `E` above it. The second is a σ-lift of representations of `GL_{k+1}` over the fields of a cyclic prime-degree step `S` of p-adic fields (`Langlands.Henniart.Numerical.CyclicPrimeStep`), where these fields are identified with the completions `F_v` and `E_w`. The declarations live in the namespace `Langlands.Automorphic.Unramified`.

Throughout, `a : S.base ≃+* F_v` and `b : S.top ≃+* E_w` are ring isomorphisms with `b (S.embedding x) = completionMap v w (a x)` for all `x` (hypothesis `hab`). They are given as ring isomorphisms rather than as `ℚ_p`-algebra isomorphisms to the canonical p-adic structures of the completions, so the statements need no `ℚ_p`-algebra instance on the completions.

## Transport of automorphisms

- `galoisTransport S w a b hab τ`: the automorphism `b⁻¹ ∘ τ ∘ b` of `S.top`, for an automorphism `τ` of `E_w` over `F_v`. It fixes `S.base`: `τ` fixes the image of `F_v`, and `hab` carries `S.embedding` to the completion map.
- `galoisTransport_apply`: `b (galoisTransport S w a b hab τ x) = τ (b x)`.
- `galoisTransport_ne_one`: if `τ ≠ 1`, then its transport is not `1`, since `b` is surjective.
- `isCyclicAlgebra_of_ne_one`: a nontrivial element `σ` of `S.Gal` makes `S.top` a cyclic algebra over `S.base` with generator `σ` and degree `S.degree` (`IsCyclicAlgebra σ S.degree`). The Galois group of `S` has prime order (`S.card_prime`), so `σ` generates it (`mem_zpowers_of_prime_card`), and `isCyclicAlgebra_of_galois_generator` applies.

## The identification

`nonempty_equiv_of_isSigmaLift_uniquePlace` has the following hypotheses.

- `E/F` is a Galois extension of number fields, `w` is the only place of `E` above `v`, and `σ₀ ≠ 1` in `Gal(E/F)` with `[E : F] = S.degree`.
- `a` and `b` are homeomorphisms.
- `A` and `B` are admissible local realizations of `GL_{k+1}` at `v` and `w`, with `B` irreducible. They satisfy `IsLiftAtDistinguishedTensor w hw σ₀ [E : F] A B`, which is the form of clause 5 of `TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement`.
- `π` and `ρ` are irreducible admissible representations of `GL_{k+1}(S.base)` and `GL_{k+1}(S.top)`. `ρ` is a σ-lift of `π` (`IsSigmaLift`) for `σ_S = galoisTransport S w a b hab τ_w`, where `τ_w = uniquePlaceCompletionAutEquiv w hw σ₀` is the automorphism of `E_w` induced by `σ₀`. The order in the σ-lift is `orderOf σ_S`, as in `BaseChange.IsSigmaLiftOnSupercuspidals`.
- The pullback of `A` along `GL_{k+1}(a)` is equivalent to `π`.

The conclusion is that the pullback of `B` along `GL_{k+1}(b)` is equivalent to `ρ`.

Proof. `distinguishedTensorLiftTransport` turns the tensor-form lift into a σ-lift of `A` to `B` for `τ_w`, with order `[E : F] = S.degree`. Since `τ_w ≠ 1`, `σ_S ≠ 1`, and `isCyclicAlgebra_of_ne_one` gives `orderOf σ_S = S.degree`. So the given σ-lift of `π` to `ρ` has order `S.degree`. Let `R` and `S'` be `π` and `ρ` transported to `GL_{k+1}(F_v)` and `GL_{k+1}(E_w)` by `a⁻¹` and `b⁻¹` (`fieldEquiv`). Then `π` and `ρ` are the pullbacks of `R` and `S'`, and `R` is equivalent to `A`. `distinguishedSigmaLiftMatch`, with `sigmaLiftUniqueness` as its uniqueness input and the trivial quasicharacter as the twist, gives an equivalence between the twist of `S'` by the trivial character and `B`. Pulling this equivalence back along `GL_{k+1}(b)` gives the conclusion. The compatibility of `σ_S` with `τ_w` that `distinguishedSigmaLiftMatch` requires is `galoisTransport_apply`. The module topology of `S.top` over `S.base` is `PadicField.padicTowerModuleTopology`.
