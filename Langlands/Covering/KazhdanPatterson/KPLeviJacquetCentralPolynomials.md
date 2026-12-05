# Annihilating polynomials of central elements on covered Levi functors

Module `Langlands.Covering.KazhdanPatterson.KPLeviJacquetCentralPolynomials`.

Throughout, `σ` is a central two-cocycle on `GL_r(F)` with values in `μ_n(F)`, the cover carries
`D.topology`, and `M̃_I = kpStandardLevi σ I` is the covered standard Levi with simple roots `I`.
`i^K_I = kpLeviInduction` and `r^K_J = kpLeviJacquet` are normalized parabolic induction and
normalized Jacquet functors inside the standard Levi family.

## Results

- **`leviNormalizedInduction_aeval_eq_zero_of_commute`** (general groups). Let `M` be closed, `L ≤ M`
  the Levi of a semidirect decomposition of a parabolic of `M`, and `z ∈ L` commuting with all of
  `M`. If a polynomial `P` annihilates the action of `z` on a smooth representation `A` of `L`,
  then `P` annihilates the action of `z` on the normalized induction of `A` to `M`.
  *Proof.* Evaluation at a point `x ∈ M` is a linear map `ev_x` from the induced space to `A`.
  Since `z` is central in `M` and lies in the Levi, `ev_x (z·f) = f(x z) = f(z x) = A(z)(ev_x f)`;
  the modulus character is trivial on the center (`closedHalfCharacter_eq_one_of_mem_center`).
  Hence `ev_x (P(z) f) = P(A(z)) (ev_x f) = 0` for all `x` (`aeval_map_apply`).
- **`kpLeviInduction_aeval_eq_zero`**: the previous result for `i^K_I`, `I ⊆ K`, and `z ∈ M̃_I`
  commuting with `M̃_K`.
- **`kpLeviJacquet_twist_aeval_eq_zero`**. Let `χ` be a character of `M̃_K` with open kernel that is
  trivial on the elements of `M̃_K` in the lifted unipotent radical `Ũ_J`, `J ⊆ K`. If `P`
  annihilates the action of `y ∈ M̃_J` on `r^K_J ρ`, then `P(χ(y)⁻¹ X)` annihilates its action on
  `r^K_J (ρ ⊗ χ)`. *Proof.* Because `χ` is trivial on the unipotent radical, the Jacquet module
  of `ρ ⊗ χ` is the Jacquet module of `ρ` twisted by `χ|_{M̃_J}`. This is the equivalence
  `Jacquet.twistActionTwistEquiv`, together with `Jacquet.Localization.trivialEquiv` and the
  twist by the inverse square root of the modulus. Then `aeval_eq_zero_of_injective_linearMap` and
  `aeval_comp_smul_eq_zero` apply.
- **`Langlands.SmoothRep.apply_eq_smul_of_iso`**: an isomorphism of smooth representations
  transports the statement "`g` acts by the scalar `d`".
- **`kpLeviJacquet_exists_monic_aeval_eq_zero`**. Let `π` be an irreducible smooth representation
  of `M̃_I`, `I_w ⊆ I`, and `y` an element of the covered torus `M̃_∅` commuting with `M̃_{I_w}`.
  Then a monic polynomial annihilates the action of `y` on `r^I_{I_w} π`.
  *Proof.* By the cuspidal theory of the covered Levi family (`kpLeviCuspidalTheory`), `π` embeds
  into `i^I_{I'} ρ` with `ρ` irreducible cuspidal. Apply `r^I_{I_w}` to this embedding. The
  filtration `kpLeviCuspidalMinimalFiltration` of `r^I_{I_w} i^I_{I'} ρ` has two kinds of graded
  pieces. Some are zero. The others are isomorphic to inductions of conjugates of `ρ` from Levis
  in which `y` is central. On those, `y` acts by the central character of the irreducible conjugate
  (Renard III.1.10, `Renard.Smooth.centralCharacter`), transported by
  `kpLeviInduction_apply_of_commute`. Hence `∏ᵢ (X − dᵢ)` kills `y` on the whole filtered module
  (`CentralEigenspaceSplitting.aeval_prod_eq_zero`). It then kills `y` on `r^I_{I_w} π`, which
  embeds in that module because `r^I_{I_w}` is exact (`kpLeviJacquet_isExact`).

## Sources

The annihilation of central elements on the terms of the geometric-lemma filtration is the
mechanism of Bernstein–Deligne–Kazhdan (1986), proof of Lemma 5.4(iii). Kaplan–Lapid–Zou
(2023), proof of Proposition 5.2(5), invoke that lemma for covers of `GL_r`.
