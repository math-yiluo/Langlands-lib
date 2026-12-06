# The integral torus in the image of the full Steinberg group

The module `Langlands.Covering.BrylinskiDeligne.IntegralKernelTorus` (namespace
`LocalSplitCover.IntegralKernel`) constructs the torus `H` of the integral root groups and
proves its properties in the tame case `(n : 𝓀[F]) ≠ 0`.

## The map `Ψ`

`psi hζ S = (lift hζ S).prod (mat q M) : St →* Cover hζ S × GL_r(F)` is the pair `(λ, mat)`,
where `r` is the Chevalley representation dimension. By
`proj_eq_one_iff`, `w ∈ ker π` exactly when the second coordinate of `Ψ(w)` is `1`; the proof of
the integral splitting works in the image of `Ψ`.

## The torus `H`

For a simple root `α_i` and `u ∈ Fˣ`, `simpleTorus i u` is the torus word `h_{α_i}(u)`.

* `lift_simpleTorus`: `λ(h_{α_i}(u))` is the image under the torus lift of
  `inl((η(α_i^∨), u)ₙ) · s(α_i^∨(u))` in the `n`-fold cover of the torus
  (`SteinbergTorusCover.steinbergHom_torusWord`, `BisectorDatum.torusCorootLift_eq_inl_mul_sectionMap`
  and the Hilbert symbol on Milnor `K₂`), where `s` is the distinguished section
  `LocalTorusCover.sectionMap` and `η` the bisector datum.
* `lift_simpleTorus_unit`: for `u` of order zero (`U0`, the kernel of
  `LocalTorusCover.orderHom`) the section term is the tame splitting
  `LocalTorusCover.integralSplitting` over `T(𝒪)`.
* `lift_simpleTorus_mul`, `tau`: hence `u ↦ τ_i(u) = Ψ(h_{α_i}(u))` is a homomorphism on `U0`
  (the symbol `(η(α_i^∨), u)ₙ` is multiplicative in `u`, `etaSymbol_mul`, and the matrices are
  the diagonal coroot matrices, `mat_simpleTorus`, `corootCharS_mul`).
* `torusPart`: `H = ⨆ i, range τ_i`.

## `H` meets the kernel trivially

`eq_one_of_mem_torusPart`: if `g ∈ H` and `g.2 = 1`, then `g = 1`. The elements of `H` are the
values `θ(u) = ∏ τ_i(u_i)` of the product homomorphism `theta` on `(support → U0)`
(`torusPart_le_range`, `theta_mulSingle`). The second coordinate of `θ(u)` is the diagonal matrix
of the character `μ ↦ ∏ u_i^⟨μ, α_i^∨⟩`. If it is `1`, the character is trivial on the weights
`wt c` of the Chevalley representation, which generate the character lattice
(the field `closure_range_wt` of the Chevalley data), so it is trivial (`eq_one_of_torusHom_eq_one`). The simple
coroots span the cocharacter lattice of the simply connected cover (`corootSpan_eq_top`, from
`splitSimplyConnectedCorootSpan`), so they form a basis (`Langlands.RootDatum.simpleCorootBasis`) with a dual basis of fundamental
weights (`Langlands.PermutationBasis.pairedBasis`), and evaluating the character at the
fundamental weights gives `u_i = 1` for every `i`.

## Conjugation

* `psi_conj_eq_of_mat`: a conjugation formula for root generators that holds in the matrices
  holds for `Ψ`; the first coordinate follows from the uniqueness of lifts
  `lift_conj_eq_of_proj`.
* `torusPart_conj`: every `g ∈ H` acts on each root line by a unit: `g Ψ(x_β(t)) g⁻¹ =
  Ψ(x_β(v t))` with `v ∈ U0`; on the generators `v = u^⟨β, α_i^∨⟩` (`mat_torusWord_conj`).
* `weylWord_neg_one`, `weylWord_eq_torusWord_mul`: `w_j(-1) = w_j(1)⁻¹` and
  `w_j(c) = h_j(c) w_j(1)` in the full Steinberg group.
* `lift_simpleTorus_conj`, `psi_simpleTorus_conj_simpleWeyl`: `Ψ(h_{α_i}(u))` conjugates
  `Ψ(w_{α_j}(1))` to `Ψ(h_{α_j}(u^⟨α_j, α_i^∨⟩) w_{α_j}(1))`. In the cover this is the torus
  action on the full Steinberg group (`SteinbergTorusCover.conj_steinbergHom`,
  `FullSteinbergGroup.characterAction_weylWord`) with the root value
  `charEval_ambientRoot_corootPoint`; in the matrices it is `mat_torusWord_conj`.
* `simpleWeyl_conj_tau_mem`, `simpleWeyl_conj_mem_torusPart`: hence conjugation by
  `Ψ(w_{α_j}(1))` maps `H` into `H` (`conj_eq_of_conj_eq_mul` turns the formula above around).

## Sources

* H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*, Ann.
  Sci. École Norm. Sup. (4) 2 (1969), §12, printed p. 58 (PDF p. 59): the integral torus in the
  universal cover and the tame splitting.
* R. Steinberg, *Lectures on Chevalley groups*, AMS University Lecture Series 66 (2016),
  Chapter 6, Lemma 37 (d)–(f), printed p. 44 (PDF p. 57): the action of the torus words on the
  root elements, the Weyl words and the torus words.
