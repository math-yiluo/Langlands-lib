import Langlands.Representation.Jacquet.CoprimeBlockConjugation
import Langlands.Representation.Jacquet.SplitIwahoriContraction
import Langlands.LocalField.FiniteExtension
import Langlands.JacquetLanglands.RegularElliptic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Separable

/-! # Slope conjugation of regular semisimple elements of `GL_n` over a local field

Let `F` be a nonarchimedean local field and `g ∈ GL_n(F)` regular semisimple. Grouping the
monic irreducible factors of the characteristic polynomial of `g` by the spectral norm of
their roots, a conjugate of `g` lies in a standard block Levi whose blocks collect the
eigenvalues of one absolute value each, in increasing order, and an element of the block Levi
over the splitting field diagonalizes it. Consequently `GL_n(F)` has arbitrarily small compact
open subgroups satisfying Casselman's Iwahori factorization and contraction conditions at
this conjugate, relative to the block parabolic.  See the paired Markdown.
-/

noncomputable section

open Polynomial Topology Filter UniqueFactorizationMonoid Function

namespace Langlands.Jacquet

open Langlands.GeneralLinear Langlands.LocalField Langlands.JacquetLanglands

universe u v

section Grouping

variable {K : Type u} [Field K]

/-- The monic irreducible factors of a monic separable polynomial `χ`, grouped by the value
of a function `val` into a linear order, give pairwise coprime monic polynomials `Q c`
indexed by the finite set `S` of values. Their product is `χ`, and every monic irreducible
factor of `Q c` has value `c`. -/
theorem exists_coprime_grouping {α : Type v} [LinearOrder α] (χ : K[X]) (hχ : χ.Monic)
    (hsep : χ.Separable) (val : K[X] → α) :
    ∃ (S : Finset α) (Q : S → K[X]), Pairwise (IsCoprime on Q) ∧ ∏ c, Q c = χ ∧
      (∀ c, Q c ∣ χ) ∧ (∀ c, (Q c).Monic) ∧
      ∀ c P, P.Monic → Irreducible P → P ∣ Q c → val P = c := by
  classical
  have hχ0 : χ ≠ 0 := hχ.ne_zero
  let fs : Finset K[X] := (normalizedFactors χ).toFinset
  have hmem : ∀ P ∈ fs, Irreducible P ∧ P.Monic := by
    intro P hP
    have hP' := Multiset.mem_toFinset.1 hP
    have hirr := irreducible_of_normalized_factor P hP'
    refine ⟨hirr, ?_⟩
    rw [← normalize_normalized_factor P hP']
    exact monic_normalize hirr.ne_zero
  have hnodup : (normalizedFactors χ).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hχ0).1 hsep.squarefree
  have hprod : ∏ P ∈ fs, P = χ := by
    apply eq_of_monic_of_associated (monic_prod_of_monic fs (fun P => P)
      fun P hP => (hmem P hP).2) hχ
    have h : ∏ P ∈ fs, P = (normalizedFactors χ).prod := by
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnodup,
        Multiset.map_id']
    rw [h]
    exact prod_normalizedFactors hχ0
  let S : Finset α := fs.image val
  let q : α → K[X] := fun c => ∏ P ∈ fs.filter (fun P => val P = c), P
  let Q : S → K[X] := fun c => q c
  have hQdvd : ∀ c, Q c ∣ χ := fun c => by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hQdvd₂ : ∀ c c' : S, c ≠ c' → Q c * Q c' ∣ χ := by
    intro c c' hcc'
    have hdisj : Disjoint (fs.filter fun P => val P = c) (fs.filter fun P => val P = c') := by
      rw [Finset.disjoint_filter]
      intro P _ h1 h2
      exact hcc' (Subtype.ext (h1.symm.trans h2))
    change q c * q c' ∣ χ
    rw [← hprod, ← Finset.prod_union hdisj]
    exact Finset.prod_dvd_prod_of_subset _ _ _
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  refine ⟨S, Q, fun c c' hcc' => (hsep.of_dvd (hQdvd₂ c c' hcc')).isCoprime, ?_, hQdvd,
    fun c => monic_prod_of_monic _ _ fun P hP => (hmem P (Finset.mem_filter.1 hP).1).2, ?_⟩
  · calc ∏ c : S, Q c = ∏ c ∈ S, q c := Finset.prod_coe_sort S q
      _ = ∏ P ∈ fs, P :=
        Finset.prod_fiberwise_of_maps_to (fun P hP => Finset.mem_image_of_mem val hP) _
      _ = χ := hprod
  · intro c P hP hirr hdvd
    obtain ⟨f, hf, hPf⟩ := (hirr.prime.dvd_finsetProd_iff (fun P => P)).1 hdvd
    obtain ⟨hfs, hfc⟩ := Finset.mem_filter.1 hf
    have hPf' : P = f :=
      eq_of_monic_of_associated hP (hmem f hfs).2 (hirr.associated_of_dvd (hmem f hfs).1 hPf)
    rw [hPf']
    exact hfc

end Grouping

section Slope

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A regular semisimple `g ∈ GL_n(F)` has a conjugate `P⁻¹gP` in a standard block Levi that
is diagonalized, by an element of the block Levi over a finite extension `E` of `F` with its
spectral local-field structure, into a diagonal matrix whose entry valuations are constant on
each block and strictly increase from one block to the next. -/
theorem exists_slope_conjugation {n : ℕ} (g : GeneralLinear n F)
    (hg : IsRegularSemisimple g) :
    ∃ (E : Type u) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (φ : F →+* E), IsClosedEmbedding φ ∧
      (∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) ∧
      ∃ (B : BlockShape n) (P : GeneralLinear n F) (h : GeneralLinear n E) (d : Fin n → Eˣ),
        P⁻¹ * g * P ∈ B.leviSubgroup F ∧ h ∈ B.leviSubgroup E ∧
        h⁻¹ * Matrix.GeneralLinearGroup.map φ (P⁻¹ * g * P) * h = Iwasawa.diagonalUnits d ∧
        (∀ x z, B.coordinateBlock x = B.coordinateBlock z →
          ValuativeRel.valuation E (d x : E) = ValuativeRel.valuation E (d z : E)) ∧
        (∀ x z, B.coordinateBlock x < B.coordinateBlock z →
          ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E)) := by
  classical
  let χ : F[X] := (g : Matrix (Fin n) (Fin n) F).charpoly
  have hχ : χ.Monic := Matrix.charpoly_monic _
  have hsep : χ.Separable := hg
  let _ : NontriviallyNormedField F := LocalGalois.localNormedField F
  obtain ⟨S, Q, hcop, hprod, hdvd, hmonic, hval⟩ :=
    exists_coprime_grouping χ hχ hsep (fun p => spectralValue p)
  let E := SplittingField χ
  have hsplitχ : (χ.map (algebraMap F E)).Splits := SplittingField.splits χ
  have hχ0 : χ.map (algebraMap F E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap F E).injective).2 hχ.ne_zero
  have hA : aeval (g : Matrix (Fin n) (Fin n) F) (∏ c, Q c) = 0 := by
    rw [hprod]
    exact Matrix.aeval_self_charpoly _
  obtain ⟨B, σ, P, h, d, hσ, hlevi, hh, hconj, hroot⟩ :=
    exists_conj_diagonal_of_isCoprime (algebraMap F E) g Q hcop hA
      (fun c => (hmonic c).ne_zero)
      (fun c => hsplitχ.of_dvd hχ0 (Polynomial.map_dvd _ (hdvd c)))
      (fun c => nodup_roots (hsep.of_dvd (hdvd c)).map)
  have hnorm : ∀ x, spectralNorm F E (d x : E) = (σ (B.coordinateBlock x) : ℝ) := by
    intro x
    have haeval : aeval (d x : E) (Q (σ (B.coordinateBlock x))) = 0 := by
      have hr := (hroot x).eq_zero
      rwa [eval_map_algebraMap] at hr
    have hint : IsIntegral F (d x : E) := Algebra.IsIntegral.isIntegral _
    exact hval _ _ (minpoly.monic hint) (minpoly.irreducible hint) (minpoly.dvd F _ haeval)
  refine ⟨E, inferInstance, FiniteExtension.valuativeRel F E,
    (FiniteExtension.normedField F E).toUniformSpace.toTopologicalSpace,
    FiniteExtension.isLocalField F E, algebraMap F E, ?_, FiniteExtension.algebraMap_vle_iff F E,
    B, P, h, d, hlevi, hh, hconj, ?_⟩
  · let _ : NontriviallyNormedField E := FiniteExtension.normedField F E
    let _ : NormedAlgebra F E := FiniteExtension.normedAlgebra F E
    have : CompleteSpace F := LocalGalois.localNormedField_complete F
    exact (algebraMap_isometry F E).isClosedEmbedding
  · let _ : ValuativeRel E := FiniteExtension.valuativeRel F E
    have hv : ∀ x y : E, ValuativeRel.valuation E x ≤ ValuativeRel.valuation E y ↔
        spectralNorm F E x ≤ spectralNorm F E y := fun x y =>
      ((ValuativeRel.valuation E).vle_iff_le).symm.trans (FiniteExtension.norm_le_iff F E x y).symm
    refine ⟨fun x z hxz => le_antisymm ?_ ?_, fun x z hxz => ?_⟩
    · rw [hv, hnorm, hnorm, hxz]
    · rw [hv, hnorm, hnorm, hxz]
    · rw [lt_iff_not_ge, hv, hnorm, hnorm, not_le]
      exact Subtype.coe_lt_coe.2 (hσ hxz)

/-- At a suitable conjugate `P⁻¹gP` of a regular semisimple `g ∈ GL_{m+1}(F)`, lying in a
standard block Levi, every identity neighborhood contains a compact open subgroup satisfying
the Iwahori factorization and contraction conditions relative to the block radical, the
block Levi and the opposite block radical. -/
theorem exists_iwahoriContraction_of_isRegularSemisimple {m : ℕ}
    (g : GeneralLinear (m + 1) F) (hg : IsRegularSemisimple g) :
    ∃ (B : BlockShape (m + 1)) (P : GeneralLinear (m + 1) F),
      P⁻¹ * g * P ∈ B.leviSubgroup F ∧
      ∀ U ∈ 𝓝 (1 : GeneralLinear (m + 1) F), ∃ L : OpenSubgroup (GeneralLinear (m + 1) F),
        IsCompact (L : Set (GeneralLinear (m + 1) F)) ∧
        (L : Set (GeneralLinear (m + 1) F)) ⊆ U ∧
        IsIwahoriContraction L (B.unipotentSubgroup F) (B.leviSubgroup F)
          (B.oppositeUnipotentSubgroup F) (P⁻¹ * g * P) := by
  obtain ⟨E, _, _, _, _, φ, hφ, -, B, P, h, d, hlevi, hh, hconj, hblock, hlt⟩ :=
    exists_slope_conjugation g hg
  exact ⟨B, P, hlevi, fun U hU =>
    exists_iwahoriContraction_of_conj_diagonal φ hφ B (P⁻¹ * g * P) hh d hconj hblock hlt hU⟩

end Slope

/-- Let `F` be a nonarchimedean local field and `g ∈ GL_n(F)` regular semisimple. Then there
are a nonarchimedean local field `E` with a closed embedding `φ : F → E` compatible with the
valuative relations, a block shape `B` of `n`, `P ∈ GL_n(F)` with `P⁻¹gP` in the block Levi
over `F`, an element `h` of the block Levi over `E` and units `d` of `E` with
`h⁻¹ φ(P⁻¹gP) h = diag(d)`, such that the valuations of the `d x` are equal within each block
and strictly increase from each block to every later block. -/
def SlopeConjugationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (g : GeneralLinear n F), IsRegularSemisimple g →
    ∃ (E : Type u) (_ : Field E) (_ : ValuativeRel E) (_ : TopologicalSpace E)
      (_ : IsNonarchimedeanLocalField E) (φ : F →+* E), IsClosedEmbedding φ ∧
      (∀ a b : F, ValuativeRel.vle (φ a) (φ b) ↔ ValuativeRel.vle a b) ∧
      ∃ (B : BlockShape n) (P : GeneralLinear n F) (h : GeneralLinear n E) (d : Fin n → Eˣ),
        P⁻¹ * g * P ∈ B.leviSubgroup F ∧ h ∈ B.leviSubgroup E ∧
        h⁻¹ * Matrix.GeneralLinearGroup.map φ (P⁻¹ * g * P) * h = Iwasawa.diagonalUnits d ∧
        (∀ x z, B.coordinateBlock x = B.coordinateBlock z →
          ValuativeRel.valuation E (d x : E) = ValuativeRel.valuation E (d z : E)) ∧
        (∀ x z, B.coordinateBlock x < B.coordinateBlock z →
          ValuativeRel.valuation E (d x : E) < ValuativeRel.valuation E (d z : E))

/-- The slope conjugation holds. -/
theorem slopeConjugation : SlopeConjugationStatement.{u} := by
  intro F _ _ _ _ n g hg
  exact exists_slope_conjugation g hg

end Langlands.Jacquet
