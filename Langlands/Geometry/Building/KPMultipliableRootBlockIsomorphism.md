# The Moy–Prasad isomorphism for the root block of a multipliable relative root

## Statement

`MultipliableRootBlockIsomorphismStatement`: let `F` be a nonarchimedean local field, `G` an
affine group over `F`, `P : ParahoricBuildingData G` satisfying the apartment axioms, `x` a
point of the apartment of `P`, and `a` a relative root of `P` that is not twice a relative root
and whose double `2a` is a relative root. For real numbers `0 < r ≤ s ≤ 2r`,

`U_{a,x,r}U_{2a,x,r} / U_{a,x,s}U_{2a,x,s} ≅ (u_{a,x,r} + u_{2a,x,r}) / (u_{a,x,s} + u_{2a,x,s})`

as abstract groups. In Lean the conclusion is

```lean
HasMoyPrasadQuotientIso
  (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (r : ℝ)) α.1))
  (Subgroup.closure (P.apartment.filtrationBlock x (fun _ => (s : ℝ)) α.1))
  ((P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α r).toAddSubgroup
  ((P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α s).toAddSubgroup
```

This is the root-block component of KP Theorem 13.5.1 (1) for a multipliable root, the case
`2 • α ∈ relativeRoots P.i` of `MoyPrasadRootBlockIsomorphismStatement` (module
`KPMinimalCongruentMoyPrasadIsomorphism`). The file states it and does not prove it.

## Objects used unchanged

- `P.apartment.filtrationBlock x f a` (module `FilteredRootProducts`) is the set product
  `U_{a,x,f(a)} · U_{2a,x,f(2a)}` of the root filtration subgroups, the block of KP Definition
  7.3.3(1), with the factor `U_{2a,x,f(2a)}` equal to `1` when `2a` is not a relative root
  (`doubleFiltration`). It is used at the constant functions `f = r` and `f = s`. The statement
  takes the subgroup it generates, as `MoyPrasadRootBlockIsomorphismStatement` does. Under the
  apartment axioms the set product is already a subgroup, `filtrationBlockSubgroup` (module
  `MoyPrasadBlockExchange`), so the closure is the block itself.
- `P.lieFiltrationData hZ hU hOrder hP` (module `KPMoyPrasadLieLattices`) is the
  `LieFiltrationData` of KP 13.3.3 built from the constructed models. Its lattice for an affine
  root `ψ` is `affineRootModelLie ψ`, the image of `Lie(𝒰_ψ)` in `Lie(G)` under the
  differential of the root subgroup inclusion `U_a → G`. Here `𝒰_ψ` is the model chosen from
  `AffineRootGroupModelStatement`. For a multipliable `a` it is a model of the whole root group
  `U_a ⊇ U_{2a}`.
- `rootBlockLie x a r = u_{a,x,r} + u_{2a,x,r}` (module `KPMoyPrasadIsomorphismStatement`), where
  `u_{b,x,r} = rootLie x b r` (module `KPLieFiltration`) is the span of the lattices of the
  affine roots `ψ` with derivative `b` and `ψ(x) ≥ r`.
- `HasMoyPrasadQuotientIso H₁ H₂ g₁ g₂` (module `KPMoyPrasadIsomorphismStatement`) says that some
  surjective homomorphism `H₁ → g₁/g₂` has kernel `H₂`. So `H₁/H₂ ≅ g₁/g₂` as abstract groups,
  stated without a normality instance for `H₂`.

## Hypotheses

- `F`, with `[Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`: a
  nonarchimedean local field of either characteristic. KP Chapter 13 (printed p. 466) works over
  a field with a Henselian discrete valuation and perfect residue field, normalized by
  `ω(k^×) = ℤ`. A local field is a special case.
- `G : GroupScheme (Spec (CommRingCat.of F))` with `[IsAffineHom G.X.hom]`: an affine group over
  `F`. KP §13.5 (printed p. 474) takes `G` connected reductive. Here, as in
  `MoyPrasadRootBlockIsomorphismStatement`, this enters through `P`: its field
  `P.isConnectedReductive : IsConnectedReductive G` (a field of `ValuationBuildingData`, which
  `ParahoricBuildingData` extends; module `ValuationBuildingData`) says that `G` is connected
  reductive.
- `P : ParahoricBuildingData G` and `hP : P.SatisfiesApartmentAxioms`: besides
  `P.isConnectedReductive`, the data of a maximal split torus, its relative roots, root groups,
  valuation of root datum and apartment, subject to the apartment axioms (V 6 on `Z(F)` and V 7
  of KP Definition 6.1.2, AS 2–AS 5 of KP Axiom 4.1.6; module `KPApartmentAxioms`). The root
  filtration subgroups `U_{a,x,r}` are those of KP Definition 6.3.4 (printed p. 218) and Lemma
  6.1.6 (printed p. 200). `hP` also enters the construction `lieFiltrationData`.
- `hZ : CentralizerModelStatement`, `hU : AffineRootGroupModelStatement`,
  `hOrder : MinimalCongruentOrderStatement`: the existence statements for the centralizer models
  `𝒵_r` (KP 13.3.3, printed pp. 470–471) and the affine root group models `𝒰_ψ` (KP 9.4.5 and
  Lemma 9.4.6), and the fact that the minimal congruent filtration is decreasing and separated
  with discrete jumps (KP Definitions B.5.2 and B.10.2). They are only arguments of
  `lieFiltrationData`. They are not premises about `x`, `a`, `r` or `s`.
- `x : P.Apartment`: a point of the apartment of `P`. Theorem 13.5.1 is stated for a point
  `x ∈ B(G)`, and the blocks are defined for points of the apartment.
- `α : relativeRoots P.i` with `∀ β : relativeRoots P.i, α.1 ≠ 2 • β.1`: `a` is non-divisible,
  the index set `Φ_nd` of the blocks in the proof of Theorem 13.5.1 (printed p. 475). This
  premise is the one of `MoyPrasadRootBlockIsomorphismStatement`. Under `hP` it follows from
  the next one: `ne_two_smul_of_two_smul_mem_relativeRoots` proves it.
- `2 • α.1 ∈ relativeRoots P.i`: `a` is multipliable (KP 2.6.7, printed p. 95; the relative root
  system `Φ(S)` may be non-reduced). Then `U_{2a} ⊂ Z(U_a)` (KP 2.6.8, printed p. 95). This is
  the added premise that singles out the case.
- `r s : ℝ≥0` with `0 < r` and `r ≤ s`: the depths of Theorem 13.5.1, `0 < r ≤ s`.
- `s ≤ 2 * r`: the condition under which the block quotient can be abelian, see below. It is
  the right-hand disjunct of the hypothesis `2 • α.1 ∉ relativeRoots P.i ∨ s ≤ 2 * r` of
  `MoyPrasadRootBlockIsomorphismStatement`, to which that hypothesis reduces when `2a` is a
  relative root. Each of the three conditions of KP §13.5 (printed p. 474) implies `s ≤ 2r`.
  Under (2), `s ≤ r₀ + 2n ≤ 2(r₀ + n) = 2r`.

The statement adds no other premise to `MoyPrasadRootBlockIsomorphismStatement`.

## Relation to `MoyPrasadRootBlockIsomorphismStatement`

`multipliableRootBlockIsomorphismStatement_of_moyPrasadRootBlockIsomorphismStatement` proves that
`MoyPrasadRootBlockIsomorphismStatement` implies `MultipliableRootBlockIsomorphismStatement`. It
applies the former with the disjunct `s ≤ 2r`. Conversely, `MoyPrasadRootBlockIsomorphismStatement`
is the conjunction of this statement and its case `2 • α ∉ relativeRoots P.i`. In that case the
second factor of both the block and `rootBlockLie` is trivial, and there is no condition on `s`.
This file does not state that case.

## Why `s ≤ 2r`

Commutators of elements of the block at depth `r` lie in `U_{2a}`, at depth `2r` or more, and they
need not lie deeper. Consider the group `U_{L/K}` of KP (2.7.2) (printed p. 110) and §C.4, with
the group law `(u, v)(u', v') = (u + u', v + v' + uū')`. For `g = (u, v)` and `h = (u', v')` one
has `gh = hg · (0, uū' − u'ū)`, and the central element `(0, uū' − u'ū)` is nonzero for suitable
`u, u'` at depth `r`. Once `s` exceeds the depth of such a commutator, the block quotient is not
abelian, while the lattice quotient is. So the condition on `s` cannot be dropped. `s ≤ 2r` is
the condition used in KP §13.5 and in `MoyPrasadRootBlockIsomorphismStatement`.

## The argument the statement rests on

This file does not carry out the following argument. It combines three ingredients from KP: the
descent of the constant-depth models in §9.8, the coordinates of Appendix C, and the descent step
of the proof of Theorem 13.5.1. Here `ω` is the valuation of `F` with `ω(F^×) = ℤ` and `o` its
ring of integers. `K` is the maximal unramified extension of `F`, with ring of integers `O`, so
`ω(K^×) = ℤ` and the residue field of `K` is algebraically closed. Finally `Γ = Gal(K/F)`, and
all depths `t` are positive.

- *Tori and roots over `K`.* By UR 2 of KP Axiom 4.1.27 (printed p. 165) there is an `F`-torus
  `T ⊃ S` such that `T_K` is a maximal `K`-split torus of `G_K` and `A(S) = A(T_K)^Γ`. So `x` is
  a `Γ`-fixed point of `A(T_K)`. Relative roots over `K` and the apartment are taken with respect
  to `T_K`. The group `G_K` is quasi-split (KP Corollary 2.3.8, printed p. 81). So the centralizer
  `T̃ = Z_{G_K}(T_K)` is a maximally split maximal torus of `G_K` (KP 2.6.8, after Assumption
  2.6.10, printed pp. 95–96). It is the base change of the `F`-torus `Z_G(T)`, so it is
  `Γ`-stable. Absolute roots, Chevalley–Steinberg systems and their fields are taken with respect
  to `T̃`. Let `B(a)` be the set of non-divisible roots `b ∈ Φ(T_K, G_K)` whose restriction to
  `S` is `a` or `2a`. This is the index set of KP Lemma 9.6.3 (printed p. 366) and of the proof
  of Proposition 9.8.3 (printed p. 376). A root `b ∈ B(a)` restricting to `2a` is not
  multipliable, since `2b` would restrict to `4a ∉ Φ`. Every root of `T_K` restricting to `a` or
  `2a` is either in `B(a)` or equal to `2b` for a multipliable `b ∈ B(a)`. For `b ∈ B(a)` let
  `H^b_t = U_{b,x,t}U_{2b,x,t}` be the block of `b` (KP Definition 7.3.3 (1) over `K`, with
  `U_{2b,x,t} = 1` when `2b` is not a root).
- *The root group of the descended model.* Let `𝒢_{x,t}` be the smooth affine model of `G` over
  `o` with connected fibres of KP §9.8.2 (printed pp. 375–376) for the constant function `t`. It
  is the descent (Fact 2.10.16, printed pp. 126–127) of the model of KP Theorem 8.5.2 (printed
  p. 311) for `G_K`. So `𝒢_{x,t}(O) = P_{x,t}(K)`, the Moy–Prasad subgroup of `G(K)` (Remark
  13.2.3, printed p. 468). By Proposition 9.8.3 the standard model `𝒮` of `S` acts on
  `𝒢_{x,t}`. Let `𝒰_{a,x,t}` be the `a`-root group of `𝒢_{x,t}` with respect to `𝒮`
  (Definition 2.11.10 and Proposition 2.11.9, printed pp. 133–134). It is a smooth closed
  subgroup scheme with connected unipotent fibres and generic fibre `U_a`. Its Lie algebra is
  the part of `𝔤_{x,t} = Lie(𝒢_{x,t})` of `S`-weights `a` and `2a`. By Proposition 9.8.3 (1)
  and its proof (with Lemma 9.6.3), `𝒰_{a,x,t}(o) = U_{a,x,t}U_{2a,x,t}`. The same proof shows
  that `H^K_t := 𝒰_{a,x,t}(O) = U_a(K) ∩ P_{x,t}(K)` is the product of the `H^b_t`,
  `b ∈ B(a)`.
- *Unique grouped factors.* Each element of `H^K_t` is a product `∏_{b ∈ B(a)} h_b` with
  `h_b ∈ H^b_t`, in a fixed order, and its factors are unique. The `T_K`-weights of
  `Lie(U_a)_K` are the roots restricting to `a` or `2a`. They form the disjoint union of the
  sets `{b, 2b} ∩ Φ(T_K, G_K)`, `b ∈ B(a)`, and these sets generate pairwise disjoint semigroups.
  So by KP Theorem 2.11.15 (printed p. 135) the product map `∏_{b ∈ B(a)} U_b → U_{a,K}` is an
  isomorphism of `K`-schemes, for any order of the factors. Each element of `U_a(K)` therefore
  has unique coordinates in the root groups `U_b(K)`. For an element of `H^K_t` these
  coordinates lie in the blocks `H^b_t`, as follows. Choose a positive system `Φ^+_K` of
  `Φ(T_K, G_K)` containing the roots that restrict to `a` or `2a`; these roots are positive on a
  cocharacter `λ` of `S` with `⟨a, λ⟩ > 0`. Let `U^±` be the corresponding unipotent radicals.
  By Proposition 13.2.5 (3) over `K` (printed p. 469), an element of `P_{x,t}(K)` is a product
  `u^- z u^+` with `u^± ∈ U^±(K) ∩ G(K)^♯_{x,t}` and `z ∈ T̃(K)`. If the element lies in
  `U^+(K)`, then `u^- = z = 1`. This is because the open cell `U^- × T̃ × U^+ → G_K`, the generic
  fibre of the open immersion of Theorem 8.5.2, is injective on points. By Proposition 7.3.12 (3)
  (printed p. 250) for the constant function `t`, `u^+` is a product of elements of the blocks
  `U_{c,x,t}U_{2c,x,t}` (Definition 7.3.3 (1)), `c ∈ Φ^+_{K,nd}`, in an order that lists `B(a)`
  first. By Theorem 2.11.15 for `U^+` and the sets `{c, 2c} ∩ Φ(T_K, G_K)`, these factors are
  the root-group coordinates of `u^+`. So for an element of `U_a(K)` the factors with
  `c ∉ B(a)` are trivial. The pure factors `U_{b,x,t}` and `U_{2b,x,t}` of Proposition 13.2.5 (3)
  do not give unique coordinates when `2b` is a root, since
  `U_{b,x,t} ∩ U_{2b}(K) = U_{2b,x,2t}`. The grouped factors used here do.
- *The quotient over `K`.* By Proposition 13.2.5 (4) over `K`,
  `[H^K_r, H^K_r] ⊂ U_a(K) ∩ P_{x,2r}(K) = H^K_{2r} ⊂ H^K_s`, because `s ≤ 2r`. So `H^K_s` is
  normal in `H^K_r` with abelian quotient. The unique factorizations in `H^K_r` and `H^K_s` make
  the product map an isomorphism `∏_{b ∈ B(a)} H^b_r / H^b_s → H^K_r / H^K_s`.
- *Lie lattices over `K`.* Let `𝔤(K)_{x,t} = Lie(𝒢_{x,t} ⊗_o O) = 𝔤_{x,t} ⊗_o O`. By KP 13.3.3
  (printed p. 470), `𝔤_{x,t} = 𝔤(K)_{x,t}^Γ`. Since `𝒢_{x,t} ⊗_o O` is the model of Theorem
  8.5.2 for `G_K`, §8.5.20 (printed pp. 320–321) decomposes its Lie algebra as
  `⊕_{c ∈ Φ^-_{K,nd}} 𝔲_{c,x,t} ⊕ 𝔱_t ⊕ ⊕_{c ∈ Φ^+_{K,nd}} 𝔲_{c,x,t}`. Here `𝔲_{c,x,t}` is the
  Lie algebra of the model `𝒰_{c,x,t}` of the block `U_{c,x,t}U_{2c,x,t}` (Theorem 8.5.2) and
  lies in the `T_K`-weights `c` and `2c`, and `𝔱_t` has weight `0`. Put
  `h^K_t = Lie(𝒰_{a,x,t}) ⊗_o O` and `h^b_t = 𝔲_{b,x,t}` for `b ∈ B(a)`. Then `h^K_t` is the part
  of `𝔤(K)_{x,t}` of `S`-weights `a` and `2a`, that is, of the `T_K`-weights that restrict to `a`
  or `2a`. So the decomposition gives `h^K_t = ⊕_{b ∈ B(a)} h^b_t`. The group of `Γ`-fixed
  points of `h^K_t` is `Lie(𝒰_{a,x,t})`, since `O^Γ = o`.
- *The lattice over `F` is `rootBlockLie`.* By KP 13.3.3 (printed pp. 470–471), `𝔤_{x,t}` is the
  `o`-span of `𝔷_t` and of the lattices `𝔲_ψ = Lie(𝒰_ψ)` for the affine roots `ψ` with
  `ψ(x) ≥ t`. Here `𝒰_ψ` is the model of KP 9.4.5 of the root group `U_c` of the derivative `c`
  of `ψ`, with `𝒰_ψ(O) = U_c(K) ∩ G(K)^1_z` for `z` on the vanishing hyperplane of `ψ` (Lemma
  9.4.6 and its proof, printed pp. 347–348). The model of `U_c` chosen through `hU` is smooth
  with the same points over `O`. So by Corollary 2.10.11 (printed p. 124) it has the same Lie
  lattice, and `affineRootModelLie ψ = 𝔲_ψ`. The Library form of this step is
  `IntegralModel.lieLattice_eq_of_unramified` (module `KPMoyPrasadLieLattices`). The action of
  `𝒮` decomposes `𝔤_{x,t}` into its `S`-weight parts (KP 2.11.7, printed p. 133). Here `𝔷_t` has
  weight `0`, and `𝔲_ψ ⊂ Lie(U_c)` has weights in `{c, 2c}` (`affineRootModelLie_le_rootLieSpace`).
  Since `a` is not divisible, `{c, 2c}` meets `{a, 2a}` only for `c ∈ {a, 2a}`. Projecting onto
  the weights `a` and `2a` therefore gives
  `Lie(𝒰_{a,x,t}) = Σ_{ψ' ∈ {a, 2a}, ψ(x) ≥ t} 𝔲_ψ = u_{a,x,t} + u_{2a,x,t} = rootBlockLie x a t`.
  So `(h^K_t)^Γ` is the lattice of the Lean statement, at both depths `r` and `s`.
- *Factors of non-multipliable roots.* For such `b`, a Chevalley–Steinberg system of
  `(G_K, T̃)` and a lift `b̃ ∈ Φ(T̃, G_K)` of `b` identify `U_b` with `R_{E/K} G_a`, where
  `E = K_{b̃}` (KP Construction 2.9.16 (2.9.2), printed p. 117). The blocks are fractional
  ideals of `E`, and by KP §C.2 and §C.5.4 the lattices `h^b_t` are the same ideals in
  `Lie(U_b) = E`. The parametrization therefore induces
  `φ_b : H^b_r / H^b_s ≅ h^b_r / h^b_s`. Another Chevalley–Steinberg system of `(G_K, T̃)`
  changes the parametrization by a scalar in `E^×` (KP Lemma 2.9.14 (1), printed p. 116). Such a
  scalar commutes with the differential, so `φ_b` does not depend on the system.
- *Factors of multipliable roots: normalization.* A Chevalley–Steinberg system of `(G_K, T̃)` and
  lifts `b̃, b̃' ∈ Φ(T̃, G_K)` of `b` with `b̃ + b̃' ∈ Φ(T̃, G_K)` identify `U_b` with
  `R_{E/K} U_{L/E}`, where `L = K_{b̃}` and `E = K_{b̃+b̃'}` (Construction 2.9.16 (2.9.3); KP §C.1,
  printed pp. 696–697). Here `E/K` is finite separable with ramification index `e`, and `L/E` is
  separable quadratic. It is ramified because the residue field of `E` is algebraically closed.
  The group law of `U_{L/E}` is that of (2.7.2), `(u, v)(u', v') = (u + u', v + v' + uū')`. KP
  §C.4 works over the base `E` (written `K` there) with the valuation `ω_E = e·ω`, normalized by
  `ω_E(E^×) = ℤ`. By the proof of Proposition C.5.1 (printed pp. 703–704), the filtration of
  `U_b(K) = U_{L/E}(E)` at `K`-depth `t` is the `ω_E`-filtration of §C.4 at index `e·t`. Let
  `x₀` be the adjusted Chevalley valuation (KP Definition 6.1.20) of the chosen
  Chevalley–Steinberg system. By Lemma 6.1.6 there is `c ∈ ℝ` with `U_{b,x,t} = U_{b,x₀,t+c}`
  and `U_{2b,x,t} = U_{2b,x₀,t+2c}`. In the notation of §C.4 (`X = U_{L/E}`, `Z` its central
  subgroup `R⁰_{L/E} G_a`), `H^b_t = X(E)_{e(t+c)} · Z(E)_{e(t+2c)}`. On the `ω_E`-scale the
  jumps are `J_{a/2a} = ½ℤ` and `J_{2a} = ℤ + ½`, and `2J_{a/2a} + ½ ⊂ J_{2a}` (KP §C.4,
  recalling Corollary 3.2.4, and the proof of Lemma C.4.1, printed pp. 699–700). On the original
  `K`-scale they are `(1/(2e))ℤ` and `(1/e)(ℤ + ½)` (§C.5.4), and the inclusion reads
  `2J_{a/2a} + 1/(2e) ⊂ J_{2a}`. The condition `s ≤ 2r` is unchanged by the rescaling: `s ≤ 2r`
  if and only if `es ≤ 2er`.
- *Jumps* (KP Lemma C.4.1). Put `(ρ, σ) = (e(r + c), e(r + 2c))` and
  `(ρ_s, σ_s) = (e(s + c), e(s + 2c))`. Let `ρ'` be the least element of `J_{a/2a}` that is
  `≥ ρ`, and `σ'` the least element of `J_{2a}` that is `≥ min(2ρ, σ) = σ` (as `r > 0`). Then
  `H^b_r = X(E)_{ρ'} · Z(E)_{σ'}` and `σ' ≤ 2ρ' + ½`. Likewise `H^b_s = X(E)_{ρ''} · Z(E)_{σ''}`
  with `(ρ'', σ'')` obtained from `(ρ_s, σ_s)`, and `ρ'' ≥ ρ'`, `σ'' ≥ σ'`.
- *Coordinates* (KP (C.4.1), (C.4.2) and Lemma C.4.2, printed pp. 700–701). Fix
  `λ ∈ L^{tr=1,max}` and put `μ = ω_E(λ)`, so that `ω_E(L⁰) = ℤ + μ + ½` (Lemma 2.8.1). The map
  `(u, v) ↦ (u, v − uūλ)` identifies `X(E)_{ρ'} · Z(E)_{σ'}` with the product of lattices
  `Y_{ρ'} × Z_{σ'}`, where `Y_ρ = {u ∈ L : ω_E(u) ≥ ρ}` and
  `Z_σ = {w ∈ L⁰ : ω_E(w) ≥ σ + μ}`. The group law becomes
  `(u, w)(u', w') = (u + u', w + w' − (z − z̄))` with `z = λūu'`. For `u, u' ∈ Y_{ρ'}` the proof
  of Lemma C.4.2 gives `ω_E(z − z̄) ≥ 2ρ' + μ + ½`, as `2ρ' ∈ ℤ` and `z − z̄ ∈ L⁰`.
- *The isomorphism of the factor.* `2ρ' + ½` lies in `J_{2a}`, and
  `2ρ' + ½ > 2ρ = e(2r + 2c) ≥ e(s + 2c) = σ_s` when `s ≤ 2r`. Since `σ''` is the least element
  of `J_{2a}` that is `≥ σ_s`, `σ'' ≤ 2ρ' + ½` and the correction `z − z̄` lies in `Z_{σ''}`.
  Hence `(u, v) ↦ (u, v − uūλ)` induces an isomorphism `φ_b` of `H^b_r / H^b_s` onto the
  additive quotient `(Y_{ρ'} × Z_{σ'}) / (Y_{ρ''} × Z_{σ''})`. By KP §C.4.5 (printed p. 702) the
  differential of (C.4.1) is the identity of `L ⊕ L⁰`, and `Lie(Y_{ρ'}) × Lie(Z_{σ'})` is the Lie
  algebra of the model of `H^b_r`. The model `𝒰_{b,x,t}` of the block is the restriction of
  scalars from `O_E` to `O` of the model of §C.4 (Proposition C.5.1, printed pp. 703–704; it is
  determined by its points over `O`, Corollary 2.10.11). So §C.5.4 (printed pp. 705–706)
  identifies the target with `h^b_r / h^b_s`. The second summand of the Lie algebra of the mixed
  model in §C.5.4 is the lattice of the doubled root.
- *Independence of the choices.* Replacing `λ` by another element `λ + δ` of `L^{tr=1,max}`
  (`δ ∈ L⁰`, `ω_E(δ) ≥ μ`) changes the second coordinate by `−uūδ`, and `uūδ ∈ L⁰`. Since
  `ω_E(uūδ) ≥ 2ρ' + μ` and `ω_E(L⁰) = ℤ + μ + ½`, `ω_E(uūδ) ≥ 2ρ' + μ + ½ ≥ σ'' + μ`. So this
  term lies in `Z_{σ''}`, and `φ_b` does not depend on `λ`. Two Chevalley–Steinberg systems of
  `(G_K, T̃)` differ by scalars `c_ã ∈ K_s^×` on the root vectors `X_ã`, `ã ∈ Φ(T̃, G_K)`.
  Lemma 2.9.14 (1) for both systems gives `c_{τã} = τ(c_ã)` for `τ ∈ Gal(K_s/K)` when `ã`
  restricts to a root of type R1 or R2, so `γ = c_{b̃} ∈ L^×`. The resulting change of the
  parametrization of Construction 2.9.16 is an automorphism of `U_{L/E}`. It is `u ↦ γu` on the
  quotient and multiplication by a scalar in `E^×` on the centre (Lemma 2.9.14 (2) for the root
  vector of `b̃ + b̃'`). Compatibility with the group law
  `(u, v)(u', v') = (u + u', v + v' + uū')` forces that scalar to be `γγ̄`. The splicing of
  Construction 2.9.16 is natural in the root vectors, so the change is `(u, v) ↦ (γu, γγ̄v)`.
  Exchanging the two lifts `b̃, b̃'` composes it with `(u, v) ↦ (ū, v̄)`. The coordinate change
  (C.4.1) commutes with `(u, v) ↦ (γu, γγ̄v)`. The map `(u, v) ↦ (ū, v̄)` turns it into the one
  for `λ̄ = λ + (1 − 2λ) ∈ L^{tr=1,max}`, which gives the same `φ_b` by the first point. KP does
  not state this comparison of parametrizations; it is derived here from Lemma 2.9.14 and
  Construction 2.9.16.
- *Equivariance.* An element `σ ∈ Γ` maps `U_b(K)` onto `U_{σb}(K)`. Since `x` is `Γ`-fixed and
  the valuation `(ϕ^x_b)_b` of the root datum of `(G_K, T_K)` is `Γ`-invariant (KP, printed
  p. 366), `σ` maps `H^b_t` onto `H^{σb}_t`. It acts on `h^K_t = Lie(𝒰_{a,x,t}) ⊗_o O` through
  the second factor and maps the `T_K`-weight spaces of `b` and `2b` to those of `σb` and `2σb`,
  so it maps `h^b_t` onto `h^{σb}_t`. Let `σ̃ ∈ Gal(K_s/F)` be a lift of `σ`. It preserves `T_K`
  and `T̃`, which come from the `F`-tori `T` and `Z_G(T)`. So it permutes `Φ(T̃, G_K)`
  compatibly with the restriction to `T_K`. The `σ̃`-conjugate of a Chevalley–Steinberg system
  of `(G_K, T̃)` is again one, because `Gal(K_s/K)` is normal in `Gal(K_s/F)` and the conditions
  of Lemma 2.9.14 are stated in terms of its action. By transport of structure,
  `σ ∘ φ_b ∘ σ⁻¹` is the isomorphism of the factor `σb` built from the conjugate system, the
  lifts `σ̃b̃, σ̃b̃'` and `σ̃(λ)`. By the independence of the choices it equals `φ_{σb}`. So the
  product isomorphism `φ = ∏_b φ_b : H^K_r / H^K_s → h^K_r / h^K_s` is `Γ`-equivariant.
- *Descent to `F`.* Taking `Γ`-fixed points of `φ` gives the statement over `F`, provided
  `H¹(Γ, H^K_s)` and `H¹(Γ, h^K_s)` vanish. This is the step of KP's proof of Theorem 13.5.1
  (printed pp. 475–476), with the depth-`s` block in place of `G(K)_{x,s}`. Here
  `H^K_s = 𝒰_{a,x,s}(O)` for the smooth affine `o`-group scheme `𝒰_{a,x,s}` with connected
  fibres. So KP Lemma 8.1.4 (printed p. 285) gives `H¹(Γ, H^K_s) = 1`, since the residue field
  of `F` is finite. The lattice `h^K_s = Lie(𝒰_{a,x,s}) ⊗_o O` is the group of `O`-points of the
  vector group over `o` of the free `o`-module `Lie(𝒰_{a,x,s})`, and the same lemma applies.
  Now `(H^K_t)^Γ = 𝒰_{a,x,t}(o) = U_{a,x,t}U_{2a,x,t}` and `(h^K_t)^Γ = rootBlockLie x a t`.
  The first vanishing makes `(H^K_r)^Γ → (H^K_r / H^K_s)^Γ` surjective with kernel
  `(H^K_s)^Γ`. The second gives `(h^K_r / h^K_s)^Γ = (h^K_r)^Γ / (h^K_s)^Γ`. So the composite
  `U_{a,x,r}U_{2a,x,r} → (H^K_r / H^K_s)^Γ → (h^K_r / h^K_s)^Γ` with the restriction of `φ` is a
  surjective homomorphism onto `rootBlockLie x a r / rootBlockLie x a s`. Its kernel is
  `U_{a,x,s}U_{2a,x,s}`, which is the conclusion `HasMoyPrasadQuotientIso`.

## KP's own route and the congruence property

KP's proof of Theorem 13.5.1 under conditions (1) and (3) applies Proposition A.5.19 (printed
pp. 641–642) to `𝒰_{a,x,r−n}` and uses the congruence property `(𝒰_{a,x,r})_n = 𝒰_{a,x,r+n}`
of Proposition C.5.1. For a multipliable root this concerns the *pure* model `𝒰_{a,x,t}`, with
`𝒰_{a,x,t}(O) = U_{a,x,t}` and `U_{a,x,t} ∩ U_{2a}(K) = U_{2a,x,2t}`. Proposition C.5.1 warns
that the property fails for it: `(𝒰_{a,x,t})_n = 𝒰_{a,x,t+n,2t+n}`. The block at constant depth
`t` is instead the group of `O`-points of the *mixed* model `𝒰_{a,x,t,t}`. For that model
Proposition C.5.1 gives `(𝒰_{a,x,t,t})_n = 𝒰_{a,x,t+n,t+n}` under its hypothesis `t ≤ 2t`,
that is, `t ≥ 0`. An application of Proposition A.5.19 to the block uses the mixed models
`𝒰_{a,x,r−n,r−n}` and `𝒰_{a,x,s−n,s−n}`, with the functoriality used in KP's proof under
condition (2). If the congruence property is taken from the hypothesis of Proposition C.5.1 as
stated, the base depths must be nonnegative, `r − n ≥ 0`. With `s ≤ r + n`, this asks for a
positive integer `n` with `s − r ≤ n ≤ r`, and no such `n` exists when `r < 1`.

That hypothesis is sufficient, not necessary. The proof of Proposition C.5.1 checks the
congruence property on the rounded pair of Lemma C.4.1. At particular depths the rounding gives
the required shift from a negative base depth. For example, take `e = 1`, the adjusted
Chevalley point and the `ω_E`-scale. The depths `−½` and `0` round to the pairs `(−½, −½)` and
`(0, ½)`. Their unit congruence shifts `(½, ½)` and `(1, 3/2)` are the rounded pairs of the
depths `½` and `1`. So this route also reaches `r = ½`, `s = 1` with `n = 1`. This file does not
determine exactly which pairs `(r, s)` the route through Proposition A.5.19 reaches. The
coordinates of §C.4 treat the whole range `0 < r ≤ s ≤ 2r` uniformly, as above, and no single
item of KP states the result for all of it.

## Further results in this file

- `ne_two_smul_of_two_smul_mem_relativeRoots`: under `hP`, if `2a` is a relative root then `a`
  is not twice a relative root. If `a = 2b`, then `4b = 2a` would be a relative root, and
  `KPApartmentData.root_multiple_eq_one_or_two` (AS 2 and the integrality of coroots; module
  `ChamberPositiveCollection`) allows only the multiples `1` and `2` of a relative root.
- `multipliableRootBlockIsomorphismStatement_of_moyPrasadRootBlockIsomorphismStatement`: the
  specialization described above.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732` (printed page = PDF
  page − 31): Corollary 2.3.8 (p. 81); 2.6.7 and 2.6.8, with the paragraph after Assumption
  2.6.10 (pp. 95–96); (2.7.2) (p. 110); Lemma 2.8.1 (p. 111); Lemma 2.9.14 and Construction 2.9.16
  (pp. 116–117); Corollary 2.10.11 (p. 124); Fact 2.10.16 (pp. 126–127); 2.11.7, Proposition
  2.11.9 and Definition 2.11.10 (pp. 133–134); Theorem 2.11.15 (p. 135); Corollary 3.2.4
  (p. 150); UR 2 of Axiom 4.1.27 (p. 165); Lemma 6.1.6 (p. 200); Definition 6.1.20 (p. 207);
  Definition 6.3.4 (p. 218); Definition 7.3.3 (1) (p. 247); Proposition 7.3.12 (3)–(5) (p. 250);
  Lemma 8.1.4 (p. 285); Theorem 8.5.2 (p. 311); §8.5.20 (pp. 320–321); 9.4.5 and Lemma 9.4.6
  (pp. 347–348); Lemma 9.6.3 and the `Γ`-invariance of the valuation before it (p. 366); §9.8.2
  and Proposition 9.8.3 with its proof (pp. 375–376); the setting of Chapter 13 (p. 466); Remark
  13.2.3 and Proposition 13.2.5 (pp. 468–469); 13.3.3 (pp. 470–471); §13.5, its conditions
  (1)–(3) and Theorem 13.5.1 (p. 474), and its proof (pp. 475–476); Proposition A.5.19
  (pp. 641–642); §C.1 (pp. 696–697); §C.2 (pp. 697–698); Lemma C.4.1 (pp. 699–700); (C.4.1),
  (C.4.2) and Lemma C.4.2 (pp. 700–701); §C.4.5 (p. 702); Proposition C.5.1 (pp. 703–704);
  §C.5.4 (pp. 705–706).
- Kaletha–Prasad, *Corrections and additions*, 1 November 2024,
  `kaletha-prasad-2024-corrections`, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`. Its first Chapter 13 entry
  (p. 49) replaces `G(k)` by `G(k)^0` in the statement of Proposition 13.5.2 (1), which is in
  §13.5. That entry does not affect Theorem 13.5.1 or the Appendix C arguments used here. The
  document has no entry on Theorem 13.5.1 or on Appendix C. Its Chapter 8 entry on Lemma 8.1.4
  (p. 37) replaces the residue field `f` by its separable closure `f_s` in the statement and
  proof. That leaves the vanishing used here, for a residue field of dimension `≤ 1`, intact.
  Its Chapter 7 entry (p. 33) adds a part (6) to Proposition 7.3.12 and leaves parts (3)–(5),
  used here, unchanged. It has no entry on the other items of the list above.
