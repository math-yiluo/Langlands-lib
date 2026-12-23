# The face terms of a leading position integral at the given test

This module states a sharper form of `LeadingFaceBlockStatement` (module `LeadingFaceBlock`). It
proves that the sharper form implies the original. The source is Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009),
no. 5, §6.9, proof of Proposition 6.9, pp. 1807–1809: the integral
\(J_{v',\Sigma_Q,\Sigma_{S'}}\) of a face \(Q\) and a parabolic \(S'\) is computed in (14)–(17),
and Lemma 5.4 is applied to each of its terms. The leading test there is the test \(\psi\) at the
centralizer position, the same for all faces. The face terms can therefore be added up over the
faces and Levi spaces into a single block with that test.

## Contents

- `LeadingFaceCommonStatement`: the proposition with the hypotheses of
  `LeadingFaceBlockStatement`, listed in `LeadingFaceBlock.md`. The two hypotheses
  `hw : u.Admissible w d` and `hf : Finite (u.grade w d)` are now named binders. The conclusion
  is
  ```
  H.CommonAt H' hw hf ψ (C.faceTerm Q L hd U n l₀ D₀ ψ hL hΦ)
    (C'.faceTerm Q L hd U' n' l₀' D₀' ψ hL' hΦ')
  ```
  `Inherited.Centralized.CommonAt` (module `LeadingFixedBlock`) says that there are a
  coefficient `c`, a number `m` and proper Levi corrections `a : Fin m → Correction u …` such
  that the block `⟨w, d, hw, hf, ψ, c, m, a, ha⟩` evaluates to the first face term for `H` and
  to the second for `H'`. So the position of the block is `w`, its depth is `d` and its leading
  test is the given `ψ`. Only `c` and the corrections are quantified. In
  `LeadingFaceBlockStatement` the block is arbitrary.

  The module does not prove the proposition.

- `leadingFaceBlock_of_common`: `LeadingFaceCommonStatement` implies
  `LeadingFaceBlockStatement`. The proof applies `Inherited.Centralized.CommonAt.exists_block`,
  which forgets the position, depth and test of the block.

## Use

Because the test is fixed, `Inherited.Centralized.CommonAt.sumFaces` adds the conclusions over
all faces and Levi spaces of a fan. `leadingBlock_of_faces` (module `LeadingCombination`) does
this. Its hypothesis `hface` has the type of `LeadingFaceCommonStatement`, with `faceFactor` and
`faceTerm` unfolded. Since these two are definitions, a proof of `LeadingFaceCommonStatement`
can be passed as `hface` directly.

## Proof route

The proof route of `LeadingFaceBlock.md` produces this form: its final step assembles the block
with the test `ψ` at the position `w` and the depth `d`. The coefficient of the block is
\(\sum_j\operatorname{mes}_j^{-1}c_j\), and its corrections are the corrections of the cells
scaled by \(\operatorname{mes}_j^{-1}\).
