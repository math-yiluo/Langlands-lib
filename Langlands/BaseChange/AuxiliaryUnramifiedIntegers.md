# Integers of an unramified extension of p-adic fields

Let `E/F` be a finite extension of p-adic fields (`PadicField`), with
local-field realizations `T` of `F` and `S` of `E` (`TopologicalData`), and
write `O_F = T.Integers`, `O_E = S.Integers`.

## Statements

* `exists_integralBasis T S`: there is an `F`-basis `b` of `E`, indexed by
  `Fin [E : F]`, such that `x ∈ O_E` exactly when all coordinates
  `b.repr x i` lie in `O_F`.
* `irreducible_relativeIntegerMap T S he hϖ`: if `E` and `F` have the same
  absolute ramification index (`he`), the image in `O_E` of a uniformizer
  `ϖ` of `O_F` is a uniformizer of `O_E`.
* `residueCardinality_eq_pow_finrank T S he`: under the same hypothesis, the
  residue field of `E` has `q_F ^ [E : F]` elements, where `q_F` is the
  number of elements of the residue field of `F`.

These are standard facts on unramified extensions (for example J.-P. Serre,
*Local Fields*, Chapter I, §4 and Chapter III, §5). They are used for the
auxiliary construction in Henniart–Herb, *Automorphic induction for GL(n)*,
Appendix A.1 (printed pp. 185–186), where the extension `E/F` is unramified.

## Proof

1. *Integral basis.* As in the Library's treatment of norms in unramified
   extensions (`Langlands.ClassFieldTheory.Local.UnitNormProof`), `O_E` is a
   finite `O_F`-module (it is finite over the integers of `Padic p`), and it
   is torsion-free, hence free since `O_F` is a principal ideal domain.
   `O_E` is the integral closure of `O_F` in `E`
   (`IsIntegralClosure.tower_top` from `integers_isIntegralClosure`), so `E`
   is the localization of `O_E` at the nonzero elements of `O_F`.
   Localizing an `O_F`-basis of `O_E` gives an `F`-basis of `E`
   (`Module.Basis.localizationLocalization`), whose number of elements is
   `[E : F]`. The coordinates of an element of `O_E` are the images of its
   `O_F`-coordinates; conversely, an element with integral coordinates is an
   `O_F`-combination of elements of `O_E`.
2. *Uniformizer.* With equal absolute ramification indices, the maximal ideal
   of `O_F` generates the maximal ideal of `O_E`
   (`map_maximalIdeal_of_ramificationIndex_eq_mul` with relative index one).
   So the image of `ϖ` generates the maximal ideal of the discrete valuation
   ring `O_E`, and is irreducible.
3. *Residue degree.* Write `e` and `f` for the absolute ramification index
   and residue degree over `Padic p`. Then `e_F f_F = [F : Q_p]`,
   `e_E f_E = [E : Q_p] = [F : Q_p][E : F]`
   (`ramificationIndex_mul_residueDegree`, `Module.finrank_mul_finrank`) and
   `e_E = e_F`, so `f_E = f_F [E : F]`; the residue cardinalities are
   `p^{f}` (`residueCardinality_eq_pow`).
