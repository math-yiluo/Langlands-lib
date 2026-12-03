import Langlands.Covering.KazhdanPatterson.KPLeviParabolicTopology
import Langlands.Covering.KazhdanPatterson.KPLeviRootModulus
import Langlands.AllField.Group.GL.UnipotentPatternHaar
import Langlands.Representation.Aubert.General.Conjugation

/-! # Diagonal Haar moduli of covered relative radicals -/

noncomputable section

open MeasureTheory Topology
open scoped NNReal

namespace Langlands.KazhdanPatterson

open GeneralLinear
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General (mulEquivHaarChar_trans_symm)

attribute [local instance] trivialCoefficientAction

universe u

section Patterns

variable {F : Type u} [Field F] {r : ℕ}

/-- The diagonal and lower entries of an upper unitriangular matrix already satisfy the
relative radical conditions. Among the strictly upper entries, only the prescribed roots
can be nonzero. -/
theorem mem_relativeUnipotent_iff_entries (I K : Finset (Fin (r - 1)))
    (g : upperUnipotent r F) :
    g.val ∈ (kpRootShape r I).unipotentSubgroup F ∧
        g.val ∈ (kpRootShape r K).leviSubgroup F ↔
      ∀ ab : UpperEntryPair r, ¬leviRadicalEntries I K ab.val → g.val ab.val.1 ab.val.2 = 0 := by
  rw [mem_kpUnipotent_iff, mem_kpLevi_iff]
  constructor
  · rintro ⟨hu, hk⟩ ⟨⟨a, b⟩, hab⟩ h
    by_cases hK : kpBlock K a = kpBlock K b
    · have hI : kpBlock I b ≤ kpBlock I a := le_of_not_gt fun hI => h ⟨hK, hI⟩
      simpa only [ite_eq_right hab.ne] using hu a b hI
    · exact hk a b hK
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b hI
      rcases lt_trichotomy a b with hab | rfl | hba
      · simpa only [ite_eq_right hab.ne] using h ⟨(a, b), hab⟩ (fun e => hI.not_gt e.2)
      · simp
      · simpa only [ite_eq_right hba.ne'] using UpperUnipotent.entry_eq_zero g hba
    · intro a b hK
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact h ⟨(a, b), hab⟩ (fun e => hK e.1)
      · exact (hK rfl).elim
      · exact UpperUnipotent.entry_eq_zero g hba

/-- Intersecting the target radical with the conjugated source parabolic imposes the
additional inequalities on the preimages of its roots. -/
theorem mem_orbitRadical_iff_entries (I J K : Finset (Fin (r - 1)))
    (w : Equiv.Perm (Fin r)) (g : upperUnipotent r F) :
    (g.val ∈ (kpRootShape r J).unipotentSubgroup F ∧
        g.val ∈ (kpRootShape r K).leviSubgroup F) ∧
      (permutation r F w)⁻¹ * g.val * permutation r F w ∈ (kpRootShape r I).parabolic F ↔
    ∀ ab : UpperEntryPair r, ¬orbitRadicalEntries I J K w ab.val → g.val ab.val.1 ab.val.2 = 0 := by
  rw [mem_relativeUnipotent_iff_entries, mem_kpParabolic_iff]
  constructor
  · rintro ⟨hV, hP⟩ ab hn
    by_cases h : leviRadicalEntries J K ab.val
    · have hi : kpBlock I (w⁻¹ ab.val.2) < kpBlock I (w⁻¹ ab.val.1) :=
        lt_of_not_ge (fun e => hn ⟨h, e⟩)
      simpa only [permutation_inv_conj_entry, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        using hP _ _ hi
    · exact hV ab h
  · intro h
    refine ⟨fun ab hab => h ab (fun e => hab e.1), ?_⟩
    intro a b hab
    rw [permutation_inv_conj_entry]
    rcases lt_trichotomy (w a) (w b) with hlt | heq | hgt
    · apply h ⟨(w a, w b), hlt⟩
      intro e
      exact hab.not_ge (by simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using e.2)
    · have := w.injective heq
      subst b
      exact (lt_irrefl _ hab).elim
    · exact UpperUnipotent.entry_eq_zero g hgt

end Patterns

section Covered

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {G : Type*} [Group G] [TopologicalSpace G] (j : G →* σ.Extension)

local notation "π" => (MonoidHom.comp (projection σ) j)

omit [TopologicalSpace G] in
/-- On the split radical, conditions imposed on projection pass to the linear image. -/
theorem kpProjectedRadical_mem_iff {W : Subgroup G} {I : Finset (Fin (r - 1))}
    (C : GeneralLinear r F → Prop)
    (hW : ∀ x : σ.Extension, x ∈ W.map j ↔
      x ∈ kpStandardUnipotent σ D hn I ∧ C (projection σ x))
    (g : GeneralLinear r F) :
    g ∈ W.map π ↔ g ∈ (kpRootShape r I).unipotentSubgroup F ∧ C g := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hu, hc⟩ := (hW (j x)).mp ⟨x, hx, rfl⟩
    exact ⟨projection_mem_kpUnipotent σ D hn hu, hc⟩
  · rintro ⟨hu, hc⟩
    let y := kpStandardRadicalEquiv σ D hn I ⟨g, hu⟩
    have hy : projection σ y.val = g := projection_kpStandardRadicalEquiv σ D hn I _
    obtain ⟨x, hx, he⟩ := (hW y.val).mpr ⟨y.2, hy.symm ▸ hc⟩
    exact ⟨x, hx, (congrArg (projection σ) he).trans hy⟩

/-- On a subgroup contained in a canonically split radical, projection is a homeomorphism
onto the image, with inverse given by the radical section. -/
def kpProjectedRadicalEquiv {W : Subgroup G} {I : Finset (Fin (r - 1))}
    (hj : letI : TopologicalSpace σ.Extension := D.topology; IsEmbedding j)
    (hW : ∀ x : W, j x.val ∈ kpStandardUnipotent σ D hn I) : W ≃ₜ* W.map π := by
  let : TopologicalSpace σ.Extension := D.topology
  let E := kpStandardRadicalEquiv σ D hn I
  let p : W →* W.map π :=
    (MonoidHom.comp π W.subtype).codRestrict _ (fun x => ⟨x, x.2, rfl⟩)
  have he (x : W) : (E.symm ⟨j x.val, hW x⟩).val = (p x).val :=
    kpStandardRadicalEquiv_symm_val σ D hn I _
  have hp : Function.Bijective p := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply hj.injective
      have heq : E.symm ⟨j x.val, hW x⟩ = E.symm ⟨j y.val, hW y⟩ :=
        Subtype.ext ((he x).trans ((congrArg Subtype.val h).trans (he y).symm))
      exact congrArg Subtype.val (E.symm.injective heq)
    · rintro ⟨b, a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
  let e := MulEquiv.ofBijective p hp
  have hy (y : W.map π) : y.val ∈ (kpRootShape r I).unipotentSubgroup F := by
    rw [← show (p (e.symm y)).val = y.val from congrArg Subtype.val (e.apply_symm_apply y),
      ← he]
    exact (E.symm ⟨j (e.symm y).val, hW (e.symm y)⟩).2
  refine ⟨e, ?_, ?_⟩
  · exact (D.continuous_projection.comp (hj.continuous.comp continuous_subtype_val)).subtype_mk _
  · apply (hj.comp IsEmbedding.subtypeVal).continuous_iff.mpr
    have hval (y : W.map π) : j (e.symm y).val = (E ⟨y.val, hy y⟩).val := by
      have h : E.symm ⟨j (e.symm y).val, hW (e.symm y)⟩ = ⟨y.val, hy y⟩ :=
        Subtype.ext ((he _).trans (congrArg Subtype.val (e.apply_symm_apply y)))
      exact congrArg Subtype.val ((E.apply_symm_apply _).symm.trans (congrArg E h))
    exact (continuous_subtype_val.comp (E.continuous.comp (continuous_subtype_val.subtype_mk hy))).congr
      (fun y => (hval y).symm)

section Modulus

variable [IsTopologicalGroup G] [LocallyCompactSpace G] {W : Subgroup G}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A lift of a kernel element acts trivially by conjugation and has modulus one. -/
theorem kpClosedNormalizerCharacter_eq_one
    (hj : Function.Injective j) (hW : IsClosed (W : Set G))
    (x : Subgroup.normalizer (W : Set G)) (hx : π x.val = 1) :
    HaarModulus.closedNormalizerCharacter W hW x = 1 := by
  have hz : j x.val ∈ Subgroup.center σ.Extension := σ.ker_projection_le_center hx
  have h : HaarModulus.normalizerConj W x = ContinuousMulEquiv.refl W := by
    ext y
    apply hj
    change j (x.val * y.val * x.val⁻¹) = j y.val
    simp only [map_mul, map_inv]
    rw [← Subgroup.mem_center_iff.mp hz (j y.val), mul_assoc, mul_inv_cancel, mul_one]
  let : LocallyCompactSpace W := hW.locallyCompactSpace
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  apply Units.ext
  change mulEquivHaarChar (HaarModulus.normalizerConj W x) = 1
  rw [h, mulEquivHaarChar_refl]

/-- The Haar modulus upon diagonal conjugation is unchanged by the canonical radical lift. -/
theorem kpClosedNormalizerCharacter_eq_entryProduct {I : Finset (Fin (r - 1))}
    (hj : letI : TopologicalSpace σ.Extension := D.topology; IsEmbedding j)
    (hU : ∀ x : W, j x.val ∈ kpStandardUnipotent σ D hn I)
    (hW : IsClosed (W : Set G)) (x : Subgroup.normalizer (W : Set G))
    (p : Fin r × Fin r → Prop) [DecidablePred p] (hp : ∀ ab, p ab → ab.1 < ab.2)
    (hpat : ∀ g : upperUnipotent r F, g.val ∈ W.map π ↔
      ∀ ab : UpperEntryPair r, ¬p ab.val → g.val ab.val.1 ab.val.2 = 0)
    (t : Fin r → Fˣ) (ht : (π x.val).val = Matrix.diagonal (fun a => (t a : F))) :
    (HaarModulus.closedNormalizerCharacter W hW x : ℝ≥0) =
      entryProduct p (fun ab => ((LocalFieldData.ofInstances F).normalizedAbsUnits
        (t ab.1 / t ab.2) : ℝ≥0)) := by
  let : LocallyCompactSpace W := hW.locallyCompactSpace
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let e := kpProjectedRadicalEquiv σ D hn j hj hU
  let H := W.map π
  let : LocallyCompactSpace H := e.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let α := (e.symm.trans (HaarModulus.normalizerConj W x)).trans e
  have hle : H ≤ upperUnipotent r F := by
    rintro _ ⟨a, ha, rfl⟩
    exact (kpRootShape r I).unipotentSubgroup_le_upperUnipotent (F := F)
      (projection_mem_kpUnipotent σ D hn (hU ⟨a, ha⟩))
  change mulEquivHaarChar (HaarModulus.normalizerConj W x) = _
  rw [← mulEquivHaarChar_trans_symm e.symm]
  change mulEquivHaarChar α = _
  apply pattern_mulEquivHaarChar hle p hp hpat t α
  intro g ab
  have ht' : ((π x.val)⁻¹ : GeneralLinear r F).val =
      Matrix.diagonal (fun a => (↑((t a)⁻¹) : F)) := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [ht, Matrix.diagonal_mul_diagonal]
    simp
  have he (z : W) : (e z).val = π z.val := rfl
  have h : (α g).val = π x.val * g.val * (π x.val)⁻¹ := by
    change π (x.val * (e.symm g).val * x.val⁻¹) = _
    rw [map_mul, map_mul, map_inv, ← he, ContinuousMulEquiv.apply_symm_apply]
  rw [h]
  change ((π x.val).val * g.val.val * ((π x.val)⁻¹).val) ab.val.1 ab.val.2 = _
  rw [ht, ht', Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [div_eq_mul_inv, Units.val_mul]
  ring

/-- Diagonal Haar modulus for a relative standard radical realized inside the cover. -/
theorem kpClosedNormalizerCharacter_relative_eq_entryProduct {I K : Finset (Fin (r - 1))}
    (hj : letI : TopologicalSpace σ.Extension := D.topology; IsEmbedding j)
    (hW : ∀ x : σ.Extension, x ∈ W.map j ↔
      x ∈ kpStandardUnipotent σ D hn I ∧ x ∈ kpStandardLevi σ K)
    (hclosed : IsClosed (W : Set G)) (x : Subgroup.normalizer (W : Set G))
    (t : Fin r → Fˣ) (ht : (π x.val).val = Matrix.diagonal (fun a => (t a : F))) :
    (HaarModulus.closedNormalizerCharacter W hclosed x : ℝ≥0) =
      entryProduct (leviRadicalEntries I K) (fun ab =>
        ((LocalFieldData.ofInstances F).normalizedAbsUnits (t ab.1 / t ab.2) : ℝ≥0)) :=
  kpClosedNormalizerCharacter_eq_entryProduct σ D hn j hj
    (fun y => ((hW (j y.val)).mp ⟨y.val, y.2, rfl⟩).1) hclosed x
    (leviRadicalEntries I K) (fun _ hab => lt_of_kpBlock_lt _ hab.2)
    (fun g => (kpProjectedRadical_mem_iff σ D hn j _ hW g.val).trans
      (mem_relativeUnipotent_iff_entries I K g)) t ht

end Modulus
end Covered

end Langlands.KazhdanPatterson
