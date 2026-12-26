# Faces as chambers of their own spaces

The module `Langlands.Endoscopy.Weighted.FaceReduction` contains two groups of lemmas about the
Euclidean `(G, M)`-family objects of `Langlands.LinearAlgebra.GMFamilies`. They are used for
Arthur's functions `d'_Q` (`GMFamily.dPrime`).

## Restriction of a family to a face

- `exists_parabolic_of_mem_faces`: every face `Q ∈ 𝓕(M)` lies in a chamber. The witness is
  `Q ∪ S` for a chamber `S` of the Levi component of `Q` (`union_mem_parabolics`).
- `family_eq_of_face`: if two chambers `P, P'` contain a face `Q`, a `(G, M)`-family takes the
  same value on `P` and `P'` at every parameter projected to `𝔞_Q` (Arthur 2005, p. 97). The
  proof applies `family_eq_of_protected_signs` and protects the roots that do not vanish on `Q`.
- `famRestrict_eq_of_subset` shows that `famRestrict` does not depend on the chamber it chooses.
  `famRestrict_const` evaluates it for the family constant on chambers.
- `dPrime_eq_dPrime_const`: for a family `d` and a chamber `P ⊇ Q`, `d'_Q` equals `d'_Q` of the
  family constant on chambers with value `d_P`. This is Arthur's remark that `d'_Q` is built from
  the single function `d_P` (Arthur 1981, §6).

## A face as a chamber

Let `Q₀` be a face and `b = faceSpace R a Q₀`.
- `isLeviSpace_faceSpace`: `b` is a Levi space.
- `mem_parabolics_faceSpace`: `Q₀` is a chamber of `b`.
- `mem_faces_faceSpace_iff` and `filter_faces_faceSpace`: the faces of `b` contained in `Q₀`
  are the faces of `a` contained in `Q₀`.
- `faceSpace_faceSpace`: such faces have the same space in `a` and in `b`.
- `extendParam_paramProj_restrictParam`: projecting to `c ≤ b` and extending back to `a` is the
  projection `paramProj a c`.
- `dPrime_faceSpace` and `primeRegular_faceSpace_iff`: for a face `Q ⊆ Q₀`, `d'_Q` of a
  constant family and its regular set `primeRegular` may be computed in `b`. One restricts the
  parameter to `b` and composes the function with `extendParam b a`.

## Sources

- J. Arthur, *An introduction to the trace formula*, §17, p. 97, in *Harmonic Analysis, the
  Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4, AMS (2005).
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, §6.
