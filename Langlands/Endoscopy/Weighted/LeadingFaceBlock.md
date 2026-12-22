# The face terms of a leading position integral over two fields

This module defines the term of one face and one Levi space in the expansion of a leading
position integral, and states that each such term is evaluated by a common `LeadingBlock` over
two local fields with the same residue field. The source is Waldspurger, *Endoscopie et
changement de caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009),
no. 5, §6.9, proof of Proposition 6.9, pp. 1807–1809. There the integral
\(J_{v',\Sigma_Q,\Sigma_{S'}}\) is written as a sum over double cosets in (14). The function
\(\chi\) of the heights is computed in (15)–(17), and Lemma 5.4 is applied to each term. The
result is stated as the proposition `LeadingFaceBlockStatement`, which the module does not prove.

## Notation

As in `LeadingBlock` and `LeadingChambers`: `H : Inherited.Centralized o u w₀` is a leading
centralizer with group `H.H.C.G`, element `H.y` of the Lie algebra of the centralizer Levi
`H.H.M.G`, orbit measure `H.measure` and stabilizer condition `H.stabilizes`.
`f : LeadingFan t S u e` is a leading fan and `C : f.Charts H` its realization over one field.
For an ambient face `Q` with `hQ : Q ∈ faces f.r f.b`, `C.face Q hQ` is the pair of parabolics
of the face, with the centralizer parabolic `(C.face Q hQ).Hq`. For a Levi space `L` with
nonzero descent coefficient `hd`, `C.J Q L hd : H.H.Parabolic (f.Tl Q L) (f.ql Q L)` is the
parabolic \(S'\) of the descent formula. The offset factor `C.C.offsetFactor Q K l₀ n` of the
chamber datum is the function \(u^G_Q\) of (14), integrated over \(x\in K\), as in the module
`WeightFaceFactor`.

## Contents

- `LeadingFan.Charts.faceFactor C Q U n l₀`: the function
  `C.C.offsetFactor Q U.compact.K l₀ n` on the rational points of `H.H.C.G`. Here `U` is the
  ambient position with compact \(K=\) `U.compact.K`, `n` is the position representative and
  `l₀` is a Levi offset. This is the factor \(\Phi_Q\) of the integral of the face \(Q\).

- `LeadingFan.Charts.faceTerm C Q L hd U n l₀ D₀ ψ hL hΦ`: the orbital integral
  `(C.J Q L hd).orbitIntegral H.y H.stabilizes hL H.measure D₀ ψ (C.faceFactor Q U n l₀) hΦ`
  of `FacetCellExpansion`, that is
  \[
  D^H(y)\int_{T_y\backslash H(F)} f_{D_0,\psi}(g^{-1}\cdot y)\,v^{S'}_{M'}(g)\,
  \Phi_Q(g)\,dg ,
  \]
  where \(f_{D_0,\psi}\) is the test inflated from `ψ` at the centralizer position `D₀`. The
  hypothesis `hL` is the stabilizer condition for the Levi of \(S'\). The hypothesis `hΦ` is the
  left invariance of \(\Phi_Q\) under \(S'(F)\), which `orbitIntegral` needs.

- `LeadingFaceBlockStatement`: take the hypotheses of `LeadingBlockStatement` up to the
  representatives `n`, `n'` and the common function `ψ`, with `H.Aligned h.1 s g` and
  `H'.Aligned h.1 s g'`. Assume in addition:
  - `H.H.M.RegularIn (remainingRoots R Z) H.y` and the same for `H'.y`;
  - Levi offsets `l₀`, `l₀'` such that, for every position `w'` admissible for `u` at depth `d`
    and representatives `m`, `m'` with `H.H.C.Carries w w' m` and `H'.H.C.Carries w w' m'`,
    there are `v'` admissible for `t` at depth `d` and common vectors `c : t.flat e S`,
    `b₀ : t.flat e R` with `HeightMotion Y.i l₀ (map H.j m * n) v v' c b₀` and
    `HeightMotion Y'.i l₀' (map H'.j m' * n') v v' c b₀` (module `LeadingHeightMotion`);
  - charts `C : f.Charts H`, `C' : f.Charts H'` of one fan `f`, a face `Q` and a Levi space `L`
    with nonzero descent coefficient;
  - a map `p : u.flat e (f.Tl Q L) → u.flat e (f.Tg Q ∩ remainingRoots R Z)` with
    `(C.face Q hQ).Hq.heightVector x = p ((C.J Q L hd).heightVector x)` for all `x`, and the
    same identity for `C'`;
  - the stabilizer conditions `hL`, `hL'` and the invariance conditions `hΦ`, `hΦ'`;
  - integrability of both integrands
    `(C.J Q L hd).faceIntegrand H.y H.stabilizes hL D₀ ψ (C.faceFactor Q U n l₀) hΦ` for
    `H.measure.ν` (module `LeadingFaceOrbit`), and of the corresponding integrand for `C'`;
  - orbit measures on \(T_y\backslash L_{S'}(F)\) for the integral models of the Levi
    subgroups of `C.J Q L hd` and `C'.J Q L hd`, and Haar measures on the rational points
    of their unipotent radicals.

  Then there is `a : LeadingBlock u (S ∩ remainingRoots R Z)` with
  `H.Evaluates a (C.faceTerm Q L hd U n l₀ D₀ ψ hL hΦ)` and
  `H'.Evaluates a (C'.faceTerm Q L hd U' n' l₀' D₀' ψ hL' hΦ')`.

## Relation to the source

In the source the factor \(\Phi_Q\) is evaluated at a translate of the centralizer element by the
position representative. Here the representative `n` is the argument of the offset factor. The
hypotheses on `l₀`, `l₀'` and `p` record the relations among heights that Waldspurger uses in
(15)–(17). The map `p` exists when the parabolic \(S'\) lies in the face parabolic of the
centralizer, and is then the orthogonal projection between the flats. The
integrability, orbit measure and Haar measure hypotheses are the analytic data of the cell
expansion `CellExpansionStatement` and of `InheritedParabolicStatement`. Their values do not
enter the conclusion, which is the equality of the face terms with the two evaluations of one
block.

## Proof route

The intended proof proceeds as follows.

1. `DoubleCosetsStatement` (module `FacetDoubleCosets`), applied with the inclusion
   `At.Inclusion.refl D₀`, gives common cells with representatives `r j` and `r' j` over the two
   fields.
2. `CellExpansionStatement` on each field expands the face term as
   \(\sum_j\operatorname{mes}(L(F)\cap n_jKn_j^{-1})^{-1}I_{S',n_j}(\psi,\chi_j)\).
3. On each cell the face factor is a function of the height. `FacePair.offsetFactor_eq_offsetCharacter`
   and `LeadingFan.Pair.offsetFactor_eq` (module `LeadingFaceWeight`, using
   `HeightDifferenceInvariantStatement`) write \(\Phi_Q(n_jx)\) as the volume of the compact
   times an offset character. The identity for `p` writes the height of the face parabolic as
   `p` of the height of \(S'\).
4. With the height motions of the representatives `(r j).n` and `(r' j).n`, the comparison
   `LeadingFan.Pair.character_eq_of_heightMotion` (module `LeadingFaceTranslation`, using
   `HeightLawStatement`) makes the functions \(\chi_j\) equal on the two fields. The same
   statement gives equal volumes.
5. `InheritedParabolicStatement` on each cell (module `FacetInheritedParabolic`) gives a common
   expansion of \(I_{S',n_j}(\psi,\chi_j)\), with positions moved by `moves_of_graded`.
6. `Inherited.Parabolic.leviMass_moves` and `LeviMassStatement` (module `FacetLeviMass`) make
   the coefficients \(\operatorname{mes}(L(F)\cap n_jKn_j^{-1})^{-1}\) equal on the two fields.
7. The block `a` has coefficient \(\sum_j\operatorname{mes}_j^{-1}c_j\). Its corrections are
   the corrections of the cells scaled by \(\operatorname{mes}_j^{-1}\), with the test `ψ` at
   position `w` and depth `d`.
