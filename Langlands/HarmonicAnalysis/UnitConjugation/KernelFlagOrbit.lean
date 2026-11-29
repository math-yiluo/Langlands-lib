import Langlands.HarmonicAnalysis.UnitConjugation.KernelFlagParabolic
import Langlands.HarmonicAnalysis.UnitConjugation.LieConjugationSliceSubmersion
import Langlands.HarmonicAnalysis.UnitConjugation.SliceUnitCentralizers

/-! # The parabolic units and the open orbit in the strict kernel-flag slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function Set _root_.Topology

universe u v

section Units

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A]

/-- The units of the flag-preserving algebra, viewed in the ambient unit group. -/
def kernelFlagUnitGroup (x : A) : Subgroup Aˣ :=
  (Units.map (kernelFlagAlgebra F x).val.toMonoidHom).range

theorem mem_kernelFlagUnitGroup_iff {x : A} {g : Aˣ} :
    g ∈ kernelFlagUnitGroup F x ↔
      ∀ k (v : A), v * x ^ k = 0 ↔ (v * (g : A)) * x ^ k = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ k v
    have hu := (mem_kernelFlagAlgebra_iff F).mp u.val.property
    have hui := (mem_kernelFlagAlgebra_iff F).mp (u⁻¹ : (kernelFlagAlgebra F x)ˣ).val.property
    refine ⟨hu k v, fun h => ?_⟩
    have h' := hui k (v * u.val.val) h
    have hv : u.val.val * (u⁻¹ : (kernelFlagAlgebra F x)ˣ).val.val = (1 : A) :=
      congrArg Subtype.val u.val_inv
    rwa [mul_assoc v, hv, mul_one] at h'
  · intro hg
    let u : (kernelFlagAlgebra F x)ˣ :=
      { val := ⟨g.val, fun k v hv => (hg k v).mp hv⟩
        inv := ⟨(g⁻¹ : Aˣ).val, fun k v hv => (hg k (v * (g⁻¹ : Aˣ).val)).mpr (by
          rwa [mul_assoc v, Units.inv_mul, mul_one])⟩
        val_inv := Subtype.ext g.val_inv
        inv_val := Subtype.ext g.inv_val }
    exact ⟨u, Units.ext rfl⟩

theorem isClosed_kernelFlagUnitGroup [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (x : A) :
    IsClosed (kernelFlagUnitGroup F x : Set Aˣ) :=
  (isClosedEmbedding_unitsMap (kernelFlagAlgebra F x) (isClosed_kernelFlagAlgebra F x)).isClosed_range

/-- The flag algebra units are continuously isomorphic to their range in the ambient units. -/
def kernelFlagUnitsEquiv [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] (x : A) :
    (kernelFlagAlgebra F x)ˣ ≃ₜ* kernelFlagUnitGroup F x := by
  let j := Units.map (kernelFlagAlgebra F x).val.toMonoidHom
  have hj := isClosedEmbedding_unitsMap (kernelFlagAlgebra F x) (isClosed_kernelFlagAlgebra F x)
  let e := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => hj.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  have he : IsInducing e :=
    (IsInducing.subtypeVal.of_comp_iff).mp hj.isEmbedding.isInducing
  let h := e.toEquiv.toHomeomorphOfIsInducing he
  exact { e with continuous_toFun := h.continuous, continuous_invFun := h.symm.continuous }

@[simp] theorem kernelFlagUnitsEquiv_val [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    (x : A) (g : (kernelFlagAlgebra F x)ˣ) :
    (kernelFlagUnitsEquiv F x g).val = Units.map (kernelFlagAlgebra F x).val.toMonoidHom g := rfl

theorem mem_kernelFlagAlgebra_of_unitGroup {x : A} (g : kernelFlagUnitGroup F x) :
    (g.val : A) ∈ kernelFlagAlgebra F x :=
  fun k v hv => ((mem_kernelFlagUnitGroup_iff F).mp g.property k v).mp hv

theorem conjugation_mem_kernelFlagStrict [TopologicalSpace A] [IsTopologicalRing A]
    {x : A} (g : kernelFlagUnitGroup F x) {y : A} (hy : y ∈ kernelFlagStrict F x) :
    conjugationHomeomorph g.val y ∈ kernelFlagStrict F x :=
  kernelFlagStrict.mul_right F
    (kernelFlagStrict.mul_left F (mem_kernelFlagAlgebra_of_unitGroup F g) hy)
    (mem_kernelFlagAlgebra_of_unitGroup F g⁻¹)

/-- Conjugation by a flag unit on the strict subspace. -/
def kernelFlagStrictHomeomorph [TopologicalSpace A] [IsTopologicalRing A] (x : A)
    (g : kernelFlagUnitGroup F x) : kernelFlagStrict F x ≃ₜ kernelFlagStrict F x where
  toFun y := ⟨conjugationHomeomorph g.val y.val, conjugation_mem_kernelFlagStrict F g y.property⟩
  invFun y := ⟨conjugationHomeomorph g⁻¹.val y.val, conjugation_mem_kernelFlagStrict F g⁻¹ y.property⟩
  left_inv y := Subtype.ext (by
    change conjugationHomeomorph g.val⁻¹ (conjugationHomeomorph g.val y.val) = y.val
    rw [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one])
  right_inv y := Subtype.ext (by
    change conjugationHomeomorph g.val (conjugationHomeomorph g.val⁻¹ y.val) = y.val
    rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one])
  continuous_toFun := ((conjugationHomeomorph g.val).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((conjugationHomeomorph g.val⁻¹).continuous.comp continuous_subtype_val).subtype_mk _

/-- The parabolic orbit of the nilpotent in the strict slice. -/
def kernelFlagOrbit [TopologicalSpace A] [IsTopologicalRing A] (x : A) : Set (kernelFlagStrict F x) :=
  {y | ∃ g : kernelFlagUnitGroup F x, conjugationHomeomorph g.val x = y.val}

theorem kernelFlagOrbit_invariant [TopologicalSpace A] [IsTopologicalRing A] (x : A)
    (g : kernelFlagUnitGroup F x) (y : kernelFlagStrict F x) :
    kernelFlagStrictHomeomorph F x g y ∈ kernelFlagOrbit F x ↔ y ∈ kernelFlagOrbit F x := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : conjugationHomeomorph k.val x = conjugationHomeomorph g.val y.val := hk
    exact ⟨g⁻¹ * k, by
      change conjugationHomeomorph (g.val⁻¹ * k.val) x = y.val
      rw [conjugationHomeomorph_mul, hk', ← conjugationHomeomorph_mul, inv_mul_cancel,
        conjugationHomeomorph_one]⟩
  · rintro ⟨k, hk⟩
    exact ⟨g * k, by
      change conjugationHomeomorph (g.val * k.val) x = conjugationHomeomorph g.val y.val
      rw [conjugationHomeomorph_mul, hk]⟩

end Units

section OpenOrbit

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]

/-- The commutator submersion makes the flag orbit open in the strictly lowering subspace. -/
theorem isOpen_kernelFlagOrbit {x : A} {m : ℕ} {e : ℕ → A} (h : IsKernelFlagSplitting x m e) :
    IsOpen (kernelFlagOrbit F x) := by
  let B := kernelFlagAlgebra F x
  let V := kernelFlagStrict F x
  let P := kernelFlagUnitGroup F x
  let xV : V := ⟨x, mem_kernelFlagStrict_self F x⟩
  let xB : B := ⟨x, kernelFlagStrict_le_kernelFlagAlgebra F x xV.property⟩
  let : CompleteSpace B := FiniteDimensional.complete F B
  let : CompleteSpace V := FiniteDimensional.complete F V
  obtain ⟨W, hWV⟩ := Submodule.exists_isCompl V
  let pr : A →L[F] V := (Submodule.projectionOnto V W hWV).toContinuousLinearMap
  have hPr (v : V) : pr v.val = v := Submodule.projectionOnto_apply_left hWV v
  let L : B →L[F] V := pr.comp B.val.toLinearMap.toContinuousLinearMap
  let z : (⊤ : Subalgebra F B) := ⟨xB, Algebra.mem_top⟩
  let D := lieConjugationDifferential (⊤ : Subalgebra F B) z
  let i (y : B) := (y, z)
  let d₀ : B →L[F] B × (⊤ : Subalgebra F B) := (ContinuousLinearMap.id F B).prod 0
  have hd₀ : HasStrictFDerivAt i d₀ (1 : B) :=
    (hasStrictFDerivAt_id (𝕜 := F) (1 : B)).prodMk (hasStrictFDerivAt_const z (1 : B))
  let f : B → V := fun y => L (lieConjugationMap (⊤ : Subalgebra F B) (i y))
  have hf : HasStrictFDerivAt f (L.comp (D.comp d₀)) (1 : B) :=
    L.hasStrictFDerivAt.comp (1 : B)
      ((hasStrictFDerivAt_lieConjugationMap_one _ z).comp (1 : B) hd₀)
  have hSurj : Surjective (L.comp (D.comp d₀)) := by
    intro v
    obtain ⟨b, hb⟩ := exists_kernelFlagAlgebra_commutator_eq F h (show -v.val ∈ V from V.neg_mem v.property)
    refine ⟨b, ?_⟩
    have hb' : b.val * x - x * b.val = v.val := by rw [← neg_sub, hb, neg_neg]
    change L (D (b, 0)) = v
    rw [show D (b, 0) = b * xB - xB * b from by simp [D, z]]
    change pr (b.val * x - x * b.val) = v
    rw [hb', hPr]
  have hfOne : f 1 = xV := by
    change pr ((1 : A) * x * (Ring.inverse (1 : B)).val) = xV
    rw [Ring.inverse_one, Subalgebra.coe_one, one_mul, mul_one]
    exact hPr xV
  have hAt : kernelFlagOrbit F x ∈ 𝓝 xV := by
    rw [← hfOne, ← hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hSurj)]
    apply Filter.mem_map.mpr
    refine mem_of_superset (Units.isOpen.mem_nhds (isUnit_one : IsUnit (1 : B))) ?_
    intro b hb
    obtain ⟨u, rfl⟩ := hb
    let g : P := kernelFlagUnitsEquiv F x u
    refine ⟨g, ?_⟩
    have he : f u.val = kernelFlagStrictHomeomorph F x g xV := by
      change pr ((lieConjugationMap (⊤ : Subalgebra F B) (u.val, z)).val) =
        kernelFlagStrictHomeomorph F x g xV
      rw [lieConjugationMap_unit]
      exact hPr (kernelFlagStrictHomeomorph F x g xV)
    exact (congrArg Subtype.val he).symm
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨g, hg⟩
  have hy : kernelFlagStrictHomeomorph F x g xV = y := Subtype.ext hg
  rw [← hy]
  apply mem_of_superset ((kernelFlagStrictHomeomorph F x g).isOpenEmbedding.image_mem_nhds.mpr hAt)
  rintro _ ⟨w, ⟨k, hk⟩, rfl⟩
  refine ⟨g * k, ?_⟩
  change conjugationHomeomorph (g.val * k.val) x = conjugationHomeomorph g.val w.val
  rw [conjugationHomeomorph_mul, hk]

end OpenOrbit

/-- For a split kernel flag in a semisimple normed algebra, the parabolic orbit of its
nilpotent element is open in the strictly lowering subspace. -/
def KernelFlagOrbitStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    (x : A) (m : ℕ) (e : ℕ → A), IsKernelFlagSplitting x m e → IsOpen (kernelFlagOrbit F x)

theorem kernelFlagOrbitOpen : KernelFlagOrbitStatement.{u, v} := by
  intro F _ _ _ A _ _ _ _ x m e h
  exact isOpen_kernelFlagOrbit h

end Langlands.HarmonicAnalysis.UnitConjugation
