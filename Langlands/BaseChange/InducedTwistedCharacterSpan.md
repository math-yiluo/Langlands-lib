# Twisted characters of parabolic inductions lie in the irreducible twisted spectrum span

The module `Langlands.BaseChange.InducedTwistedCharacterSpan` transfers the Library theorem
`twistedLeviInducedSpan` (module `Langlands.BaseChange.TwistedLeviInducedSpanProof`), stated
for relative induction between Levi products, to parabolic induction into `GL_n(E)` itself.

## Results

Let `F` be a nonarchimedean local field of characteristic zero and `E` a field that is a
cyclic `F`-algebra (`IsCyclicAlgebra σ l`) with its module topology. Let `0 < n` and give
`GL_n(E)` any σ-algebra and topology instances with `BorelSpace`, `T2Space`,
`LocallyCompactSpace` and `TotallyDisconnectedSpace`. Let `μ` be a Haar measure on `GL_n(E)`,
`B : GeneralLinear.BlockShape n` a standard block shape (here `B` may have a single block),
`Ξ` an irreducible admissible representation of the Levi product `B.Levi E` on `X : Type z`,
and `BΞ : Ξ ≅ Ξ ∘ σ` an isomorphism onto its conjugate under the entrywise action `leviAut σ B`
of `σ`. Put `Ind_B(Ξ) = Induction.smoothInduced (B.parabolic E) (Ξ.comp (B.leviProjection E))`,
the unnormalized smooth induction from the standard upper block parabolic subgroup, and let
`TwistedPaleyWiener.inducedSigmaIntertwiner σ B Ξ BΞ` be the induced isomorphism of
`Ind_B(Ξ)` onto its σ-conjugate.

- `twistedDistribution_inducedSigma_mem_span_twistedSpectrum`: if `Ind_B(Ξ)` is admissible,
  its twisted character `twistedDistribution μ Ind_B(Ξ) h (inducedSigmaIntertwiner …)` lies in
  the `ℂ`-span of `twistedSpectrum μ (entrywiseAut σ n)`. That set consists of the twisted
  characters of the irreducible admissible representations of `GL_n(E)` with carrier in
  `Type z`, each with any isomorphism onto its σ-conjugate. The induction need not be
  irreducible.
- `dual_twistedDistribution_inducedSigma_eq_zero`: consequently, a linear functional
  `Λ` on `Distribution (GL_n(E))` that vanishes on `twistedSpectrum μ (entrywiseAut σ n)`
  vanishes at the twisted character of every such admissible induction.

This is the finite-length property of parabolic induction, in the form used for twisted
traces: the twisted trace of a finite-length σ-stable representation is a combination of
twisted traces of irreducible σ-stable subquotients (Henniart–Lemaire 2011, II.5.5; Rogawski
1988, §§2–4).

## Proof

1. **The one-block Levi product.** Let `T = CuspidalSupport.LeviAdmissibility.oneBlock n hn`
   be the block shape with one block. `T.singleBlockLeviEquivContinuous` is a topological group
   isomorphism `e : T.Levi E ≃ₜ* GL_n(E)` given by the Levi embedding. The parabolic subgroup of
   `T` is the whole group (`singleBlock_parabolic_eq_top`), so `B.parabolic E ≤ T.parabolic E`.
   The Levi products carry the Borel σ-algebras and the topological instances
   `levi_t2Space_of_finite` etc., as in `TwistedLeviInducedSpanStatement`. Put
   `μ₁ = μ.map e.symm`, a Haar measure on `T.Levi E` with `μ₁.map e = μ`.
2. **Span inside `T.Levi E`.** `twistedLeviInducedSpan` applied to `T`, `B`, `μ₁`, `Ξ` and `BΞ`
   gives admissibility of the relative induction of `Ξ` from `B` to `T`. It also puts its
   twisted character, with `relInducedSigmaIntertwiner σ T B Ξ BΞ`, in the span of
   `twistedSpectrum μ₁ (leviAut σ T)`.
3. **Pushing forward the spectrum.** `Distribution.pushforward e` maps each irreducible twisted
   character of `T.Levi E` into the span of `twistedSpectrum μ (entrywiseAut σ n)`. For an
   irreducible admissible `π₁` with `A₁ : π₁ ≅ π₁ ∘ leviAut σ T`, the representation
   `π = π₁ ∘ e⁻¹` is irreducible and admissible (`isAdmissible_comp_continuousMulEquiv`,
   `isIrreducible_comp_continuousMulEquiv_iff`). `A₁` is still an isomorphism onto the
   σ-conjugate because `e` intertwines `leviAut σ T` with `entrywiseAut σ n`
   (`levi_equiv_symm_entrywiseAut`). `pushforward_twistedDistribution` identifies the
   pushforward of the twisted character of `(π₁, A₁)` with that of `(π, A₁)`. Since the
   pushforward is linear, the twisted character from step 2 pushes forward into the span.
4. **Identifying the two inductions.** `relParabolicEquiv e` and
   `Induction.precomposeSmoothInducedGroupEquiv` give an isomorphism `Ψ` from the induction to
   `GL_n(E)`, precomposed with `e`, onto the relative induction. `Ψ` intertwines the two induced
   σ-isomorphisms. The check is pointwise, by `TwistedPaleyWiener.eval_inducedSigmaIntertwiner`
   and `levi_equiv_leviAut`. `twistedDistribution_eq_of_equivariant` then equates their twisted
   characters for `μ₁`. `pushforward_twistedDistribution_comp` identifies the pushforward of
   the twisted character of the precomposed induction with the twisted character of `Ind_B(Ξ)`
   for `μ`. Combining this with step 3 gives the first result.
5. The second result follows because the span lies in the kernel of `Λ`.

The transport lemmas used in steps 3–4 (`relParabolicEquiv`, `levi_equiv_symm_entrywiseAut`,
`levi_equiv_leviAut`, `pushforward_twistedDistribution`, `pushforward_twistedDistribution_comp`)
are those of the module `Langlands.BaseChange.TwistedPaleyWienerReduction`.

## Sources

- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.5.2–II.5.5, printed pp. 100–104.
- J. D. Rogawski, *Trace Paley–Wiener theorem in the twisted case*, Trans. Amer. Math. Soc. 309
  (1988), §§2–4.
