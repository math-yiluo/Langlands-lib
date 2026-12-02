# Resolution of a proper model of a smooth curve

`Langlands.AbelianScheme.CurveModelResolutionStatement` takes a smooth proper
geometrically connected curve `c : C ⟶ Spec K` over the fraction field of a
discrete valuation ring `R`. It assumes a proper flat `x : X ⟶ Spec R` with
`i : C ⟶ X` exhibiting `C` as its generic fibre. It asserts the existence of
a proper `r : Y ⟶ X` and `j : C ⟶ Y` with `j ≫ r = i` such that `(Y, r ≫ x, j)`
is a regular proper model in the sense of `IsRegularProperModel`.

The statement specializes the existence part of *Semistable Reduction*,
Lemma 8.3, to proper models and geometrically connected curves. Properness
makes `x` of finite type, so the hypotheses on `x` and `i` give a model as in
Section 8. Lemma 8.3 supplies a resolution of `X` and says that the
resolution is a model of `C` with the given generic-fibre identification.
The resolution morphism is proper by the definition of a resolution as a
modification with regular source. Its composite with `x` is therefore
proper as well. The generic-fibre identification gives both the pullback
square for `r ≫ x` and the equality `j ≫ r = i`.

The discrete valuation ring is arbitrary. Lemma 8.2 and the proof of
Lemma 8.3 verify condition (4) of Lipman's theorem for these models.

## Sources

- The Stacks Project, version ed88ff78, *Semistable Reduction*,
  `stacks-project-ed88ff78-semistable-reduction`, SHA-256
  `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`.
  Section 8 (tag 0C2R, p. 33) and Lemmas 8.2–8.3 (tags 0C2T and 0C2U,
  pp. 33–34). [Lemma 8.3](https://stacks.math.columbia.edu/tag/0C2U)
- The Stacks Project, version ed88ff78, *Resolution of Surfaces*,
  `stacks-project-ed88ff78-resolution-of-surfaces`, SHA-256
  `6c6efffce73e982fa6c090792042a1842e7f53816a18c24ea172749571fa3db7`.
  Definition 14.1 (tag 0BGK, p. 39) and Theorem 14.5, (4) implies (2)
  (tag 0BGP, p. 42). [Theorem 14.5](https://stacks.math.columbia.edu/tag/0BGP)
