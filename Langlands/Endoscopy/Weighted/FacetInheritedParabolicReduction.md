# Lemma 5.4 from the descent of §5.3

This module concerns Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, Ann. Inst. Fourier 59
(2009), Lemma 5.4 on pp. 1791–1792, in the form
`Facet.InheritedParabolicStatement` of `FacetInheritedParabolic`. It
introduces `Facet.FullParabolicStatement`, the case of that lemma in which
the parabolic is the whole group. The theorem
`Facet.inheritedParabolic_of_inputs` derives `InheritedParabolicStatement`
from five Library statements:

- `FaceAverageStatement` of `FacetFaceAverage` (the descent of §5.3);
- `RadicalMeasureStatement` of `FacetRadicalTest` (positive roots and grid
  for the change of variables along the radical);
- `LeviBaseStatement` of `FacetLeviBase`, in each of the two fields;
- `HeightLawStatement` of `FacetHeightLaw`, of which only the first clause,
  equality of the volumes of the compact opens, is used;
- `FullParabolicStatement`, in each of the two fields.

This file proves none of these five statements.

## The whole group

Notation is as in `FacetInheritedParabolic`. `FullParabolicStatement`
assumes the standing hypotheses of Lemma 5.4 on the residue field, the
rank, the transport `t` and the position `v` (`WaldspurgerGood N (ringChar
k)`, `Module.finrank ℤ D.X ≤ N`, `t.Invariant e`, `t.Position v₀`,
`t.Position v` and finiteness of the grade at \((v,d)\)). It considers
`J : Y.Parabolic R q`, a rational parabolic \(Q=LU\) whose Levi has all the
roots \(R\) of the ambient chart, a compact open `U : Y.At Z` with mass
\(\operatorname{vol}(K_v)\) = `U.volume`, and a representative \(n\) in the
special compact. For every height function \(\chi\) and every test
\(\varphi\) at \((v,d)\) it asserts `J.Expands U n χ φ (U.volume * χ 0)` with
the empty family of corrections. With \(f\) the inflation of \(\varphi\),
this says that for every regular \(z\), every choice of the stabilizer
inclusions and orbit measures, and every Haar measure on the radical,

\[
 I_{Q,n}=\operatorname{vol}(K_v)\,\chi(0)\,J_M^G(z,f).
\]

This is Lemma 5.4 for \(Q=G\), with \(\varphi_G=\operatorname{vol}(K_v)
\chi(0)\varphi\) and \(\varphi_{L'}=0\) for \(L'\ne G\). When the Levi has all
the roots, \(Q=G\) and its unipotent radical is trivial, so the radical mass
cancels the integral over \(U(F)\). The whole-group height is additive
and vanishes on every compact subgroup. Here \(n\) belongs to the special
compact at \(v_0\) and \(x\) belongs to \(K_v\), so
\(H_G(nx)=H_G(n)+H_G(x)=0\). In
\[
 \int_{T_z(F)\backslash G(F)} f(\operatorname{Ad}((gnx)^{-1})z)\,
 v_M^G(gnx)\,dg
\]
the test and the weight depend on \(g\) only through \(gnx\). Right
translation by \(nx\) preserves the quotient measure, so this integral does
not depend on \(x\). With the factor \(\Delta_G(z)^{1/2}\) it is
\(J_M^G(z,f)\). The integral over \(K_v\) contributes
\(\operatorname{vol}(K_v)\).

The statement quantifies over all `J : Y.Parabolic R q`, not only over the
whole group `Inherited.top` of `FacetInheritedTop`. The Levi chart `J.L` and
its inclusion `J.l` into the ambient group are arbitrary data of
`Inherited.Parabolic` whose Levi has the roots \(R\).

## The proof

`inheritedParabolic_of_inputs` treats the two cases \(T=R\) and \(T\ne R\).

**The whole group.** If \(T=R\), take \(c=\operatorname{vol}(K_v)\chi(0)\)
and no corrections. `FullParabolicStatement` in each field gives the two
expansions, with the coefficients `U.volume * χ 0` and `U'.volume * χ 0`.
The first clause of `HeightLawStatement` at \((v,d)\) gives
`U.volume = U'.volume`. The conditions on the corrections are vacuous.

**A proper face.** If \(T\subsetneq R\), take \(c=0\).

1. `Inherited.Parabolic.exists_paired_slices` gives one transport \(s\) on
   \(T\) and slices `L : J.Slice s v' d`, `L' : J'.Slice s v' d`. Its
   inputs are `leviParabolics`, `LeviBaseStatement` in both fields,
   `subsystemTransportStatement` and `subsystemLatticeStatement`.
   `finiteGrade` gives the finiteness of the grades of \(t\) and \(s\) at
   \(v'\).
2. `RadicalMeasureStatement` at \(v'\), for `D₁`, `D₂`, `J` and `J'`, gives a
   linear form \(w\) vanishing on a root exactly when the root lies in
   \(T\), a grid index \(c\), and radical measures `M`, `M'`.
3. `RadicalMeasure.integral_eq_slice` of `FacetMovedIntegral`, with
   `radicalIntegral` and `Parabolic.weight_unipotent_mul`, moves the
   integral to \(v'\): `D₁.volume⁻¹ • J.integral … = L.integral z hl ml D₁
   (At.Inclusion.refl D₁) ψ₀`, where `ψ₀ = t.movedTest s J.sub w c χ ψ` is
   the height-dependent translated test. The same holds for `J'`, `D₂`,
   `n'` and `M'`.
4. `FaceAverageStatement`, applied to `L`, `L'`, the compacts `D₁`, `D₂`
   with their identity inclusions and the test `ψ₀`, gives equal mean tests
   `φ₀ := J.meanTest D₁ (refl) ψ₀ = J'.meanTest D₂ (refl) ψ₀`, corrections
   \(a_j\) with roots strictly inside \(T\), the descents
   `L.integral … - L.value … φ₀ = ∑ j, (a j).coefficient * (E j).value …`
   and the corresponding one for `L'`, and their admissibility.
5. The first clause of `HeightLawStatement` at \((v',d)\) gives
   `D₁.volume = D₂.volume`.
6. The corrections are `Fin.cons` of one top correction and the \(a_j\)
   scaled by `D₁.volume` (`Correction.smul`). The top correction is
   `Slice.correction` with roots \(T\), transport \(s\), position \(v'\),
   depth \(d\), test `φ₀` and coefficient `D₁.volume`. In the two fields it
   is realized by `L.lower` and `L'.lower`. Its value is `Slice.value` at
   `φ₀` (`Slice.lower_value`). The scaled corrections keep the lower data
   `E j`, `E' j` (`Lower.smul`, `Lower.smul_value`). Hence
   \[
    I_{Q,n}=\operatorname{vol}(K_{v'})\Bigl(J_M^{L}(z,\varphi_0)
     +\sum_j c_jJ_M^{L_j}(z,\varphi_j)\Bigr),
   \]
   and the same in the second field, after replacing its volume by
   `D₁.volume` and its mean test by `φ₀`.
7. The roots of all corrections lie in \(T\). The top correction is
   admissible by `Transport.Restricts.admissible` for the restriction of
   \(t\) to \(s\). The others are admissible by step 4.
