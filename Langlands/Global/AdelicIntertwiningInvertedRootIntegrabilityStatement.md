# Convergence of intertwining integrals on the inverted-root tube

Module `Langlands.Global.AdelicIntertwiningInvertedRootIntegrabilityStatement`.

## Statement

`Langlands.Global.IntertwiningInvertedRootIntegrabilityStatement` is the following proposition.
The setting is that of `IntertwiningInvertedRootCuspidalTestContinuationStatement` (a standard
parabolic family `𝓕` of `G` over a number field `F`, a maximal compact subgroup `K` of `G(𝔸)`
with `P_∅(𝔸) K = G(𝔸)` whose intersection with every standard Levi is maximal compact, a closed
matrix embedding `rho`, a smoothness datum `hsmooth`). Let `I'`, `J` be standard indices, `n` a
rational point normalizing the maximal split torus and `c : M_J → M_{I'}` such that `(n, c)`
presents an element of `W(P_{I'}, P_J)` (`IsWeylConjugation`), and let `φ'` be automorphic on
`U_{I'}(𝔸) M_{I'}(F) \ G(𝔸)`. Then there is a bound `R` such that for every
`μ ∈ X^*(P_{I'}) ⊗ ℂ` with `R < B(Re μ|_{A_{I'}}, β)` for every root `β` of `A_{I'}` in
`U_{I'}` inverted by `n` (`StandardParabolicFamily.IsInvertedRootRegular`) and every
`g ∈ G(𝔸)`, the intertwining integrand

`v ↦ φ'_μ(n⁻¹ v g)` (`IsIwasawaCompact.intertwiningIntegrand`, with the twist
`φ'_μ = φ' · m_{P_{I'}}^μ` for the Iwasawa compact of `P_{I'}` induced by `K`)

is integrable on `(U_J(F) ∩ n U_{I'}(𝔸) n⁻¹) \ U_J(𝔸)` for the quotient of the Haar measure of
`U_J(𝔸)` normalized by `vol(U_J(F) \ U_J(𝔸)) = 1` (`intertwiningMeasure`).

## Sources and derivation

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series* (2024), §2.2, p. 191
(TeX `1911.02342.tex` lines 431–437): for every automorphic form `φ ∈ 𝒜_P` on
`U(𝔸) M(F) \ G(𝔸)` and every `w ∈ W(P, Q)`, the integral
`∫ φ_λ(w⁻¹ u g) du` over `(w U_P w⁻¹ ∩ U_Q)(𝔸) \ U_Q(𝔸)` converges locally uniformly in `g` and
`λ` provided that `⟨Re λ, α^∨⟩ ≫ 0` for every root `α ∈ Φ_P` with `wα < 0` (the Haar measure of
the adelic points of a unipotent group `V` being normalized by `vol(V(F) \ V(𝔸)) = 1`). The bound
depends on `φ`. This is the source of the statement for an arbitrary automorphic input `φ'`, with
`P = P_{I'}`, `Q = P_J` and `w = n`.

Bernstein–Lapid cite Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series* (1995),
II.1.6, Remark and Proposition (i), (iv), pp. 87–89 (chapter file `06.1_pp_78_100_Definitions.pdf`,
PDF pages 10–12). There an equivalence class `𝔓` of irreducible automorphic representations of
`M` is fixed, `π ∈ 𝔓`, and `φ_π` lies in the `π`-isotypic part of
`A(U(𝔸) M(k) \ G)`. The integral `M(w, π) φ_π (g) = ∫ φ_π(w⁻¹ u g) du` is taken over
`(U'(k) ∩ w U(k) w⁻¹) \ U'(𝔸)`. Part (iv) states absolute convergence, uniform for `g` in
compact sets, when `⟨Re π, α̌⟩ ≫ 0` for every root `α ∈ R(T_M, G)` with `α > 0` and `wα < 0`,
where `α̌` is the projected coroot of `α`. Its proof decomposes `w` into the elementary elements
`w_α` of I.1.7–I.1.8. For this fixed inducing family, twisting by `μ ∈ X^*(P) ⊗ ℂ` replaces `π` by
`π ⊗ μ` and `Re π` by `Re π + Re μ`, so the condition becomes `⟨Re μ, α̌⟩ ≫ 0` with a bound
depending on `π`. A general automorphic form need not lie in a single such family. By the Lemma
of I.3.2, pp. 41–43 (chapter file `05.3_pp_40_48_Cuspidal_components.pdf`), it is a finite sum of
forms with possibly different central characters of `Z_M`, multiplied by polynomials in
`log m_P`, so it has in general several real exponents. The statement therefore rests on
Bernstein–Lapid §2.2 for its general input.

The Library integrates over `(U_J(F) ∩ n U_{I'}(𝔸) n⁻¹) \ U_J(𝔸)`, which is Mœglin–Waldspurger's
rational quotient `(U'(k) ∩ w U(k) w⁻¹) \ U'(𝔸)`, since the rational points of `U_J` lying in
`n U_{I'}(𝔸) n⁻¹` are the rational points of `U_J ∩ n U_{I'} n⁻¹`. The Remark of II.1.6 compares the
two quotients. The integrand is left invariant under `U_J(𝔸) ∩ n U_{I'}(𝔸) n⁻¹`, and the quotient
of this group by its rational points has volume `1`. Hence the integral of `|φ'_μ(n⁻¹ v g)|` over
the rational quotient equals its integral over the adelic quotient
`(U_J(𝔸) ∩ n U_{I'}(𝔸) n⁻¹) \ U_J(𝔸)` of Bernstein–Lapid. Absolute convergence there is the
integrability asserted for `intertwiningMeasure`.

The roots `α ∈ Φ_{P_{I'}}` (roots of `A_{I'}` in `U_{I'}`) with `nα < 0` are the inverted roots of
`StandardParabolicFamily.invertedRoots`: a positive lift `χ` of `α` with `n · χ` negative
restricts to `nα`, and conversely. Regularity is measured, as in `IsRegularParameter`, by the
root forms `B(Re μ|_{A_{I'}}, β)` of the Weyl-induced positive form `B`. For a parameter of
`A_{I'}` and a lift `χ` of `β`, this is `B(Re μ, χ)`, a positive multiple of `⟨Re μ, χ^∨⟩`, so the
condition `⟨Re μ, α^∨⟩ ≫ 0` for the inverted roots is `R`-regularity for the inverted roots for a
suitable `R`.
