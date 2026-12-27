import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexFullAssembly

/-! # Complex classical parameters in the trivial and torus cases -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean Langlands.RealReductive
open scoped _root_.Matrix

universe w

theorem bcParameter_zero (b : Family) (χ : TorusCharacter 0) : bcParameter b χ = 1 := by
  apply MonoidHom.ext
  intro z
  apply Subtype.ext
  rw [coe_bcParameter, show torusValue χ z = 1 from funext fun i => Fin.elim0 i, map_one]
  rfl

theorem IsBCParameter.eq_one {b : Family} {π : HilbertRepresentation.{0,w} (points b 0 ℂ)}
    {φ : ComplexWeil →* points (dualFamily b) 0 ℂ} (h : IsBCParameter b π φ) : φ = 1 := by
  obtain ⟨d, -, -, g, -, hc⟩ := h
  apply MonoidHom.ext
  intro z
  apply Subtype.ext
  rw [hc, dualParameter, bcParameter_zero]
  simp

section Plane

local instance : NeZero (size .sp (0 + 1)) := ⟨by decide⟩

/-- In the hyperbolic plane, determinant one forces an isometry to be diagonal. -/
theorem plane_entries (g : evenSO 0 true ℂ) :
    g.val.val 0 0 * g.val.val 1 1 = 1 ∧ g.val.val 0 1 = 0 ∧ g.val.val 1 0 = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := g.val.val
  have hg := (Subgroup.mem_inf.mp g.property).1
  rw [mem_isometries, evenGram_eq] at hg
  have hJ : evenForm 0 = !![(0 : ℂ), 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hJ] at hg
  have hA : Aᵀ * !![(0 : ℂ), 1; 1, 0] * A = !![(0 : ℂ), 1; 1, 0] := hg
  have hd := (Subgroup.mem_inf.mp g.property).2
  rw [MonoidHom.mem_ker, Units.ext_iff] at hd
  change A.det = 1 at hd
  rw [Matrix.det_fin_two] at hd
  have h00 := congr_fun (congr_fun hA 0) 0
  have h01 := congr_fun (congr_fun hA 0) 1
  have h11 := congr_fun (congr_fun hA 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  have hu : A 0 0 * A 1 1 = 1 := by linear_combination (hd + h01) / 2
  refine ⟨hu, ?_, ?_⟩
  · change A 0 1 = 0
    linear_combination (A 0 0 / 2) * h11 - A 0 1 * hu
  · change A 1 0 = 0
    linear_combination (A 1 1 / 2) * h00 - A 1 0 * hu

/-- Extract the first coordinate of a special orthogonal matrix on the hyperbolic plane. -/
def planeUnit (g : evenSO 0 true ℂ) : ℂˣ :=
  ⟨g.val.val 0 0, g.val.val 1 1, (plane_entries g).1, (mul_comm _ _).trans (plane_entries g).1⟩

/-- The standard cocharacter of `SO₂`. -/
def planeDiagonal : ℂˣ →* evenSO 0 true ℂ :=
  evenParameter 0 (fun _ => ContinuousMonoidHom.id ℂˣ)

theorem planeDiagonal_entries (t : ℂˣ) :
    (planeDiagonal t).val.val = !![(t : ℂ), 0; 0, ((t⁻¹ : ℂˣ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem planeUnit_planeDiagonal (t : ℂˣ) : planeUnit (planeDiagonal t) = t := by
  apply Units.ext
  rfl

theorem planeDiagonal_planeUnit (g : evenSO 0 true ℂ) : planeDiagonal (planeUnit g) = g := by
  apply Subtype.ext
  apply Units.ext
  rw [planeDiagonal_entries]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact (plane_entries g).2.1.symm
  · exact (plane_entries g).2.2.symm
  · rfl

/-- The split special orthogonal group of the plane is the one-dimensional torus. -/
def planeEquiv : ℂˣ ≃* evenSO 0 true ℂ where
  toFun := planeDiagonal
  invFun := planeUnit
  map_mul' := map_mul planeDiagonal
  left_inv := planeUnit_planeDiagonal
  right_inv := planeDiagonal_planeUnit

theorem continuous_planeEquiv : Continuous planeEquiv :=
  continuous_evenParameter 0 (fun _ => ContinuousMonoidHom.id ℂˣ)

theorem continuous_planeEquiv_symm : Continuous planeEquiv.symm := by
  have hc : Continuous fun g : evenSO 0 true ℂ => g.val.val :=
    Units.continuous_val.comp continuous_subtype_val
  exact Units.continuous_iff.mpr ⟨hc.matrix_elem 0 0, hc.matrix_elem 1 1⟩

theorem evenParameter_plane (χ : TorusCharacter 1) (z : ComplexWeil) :
    evenParameter 0 χ z = planeDiagonal (χ 0 z) := by
  apply Subtype.ext
  rw [coe_evenParameter, planeDiagonal, coe_evenParameter]
  congr 1
  funext i
  fin_cases i
  rfl

theorem evenReflect_plane (g : evenSO 0 true ℂ) : evenReflect 0 g = g⁻¹ := by
  obtain ⟨t, rfl⟩ := planeEquiv.surjective g
  change evenReflect 0 (planeDiagonal t) = (planeDiagonal t)⁻¹
  rw [← map_inv]
  apply Subtype.ext
  rw [coe_evenReflect, planeDiagonal, coe_evenParameter, coe_evenParameter,
    outerReflection_conj_diagonal]
  congr 1
  funext i
  fin_cases i
  rfl

theorem plane_comm (g x : evenSO 0 true ℂ) : g * x = x * g := by
  obtain ⟨a, rfl⟩ := planeEquiv.surjective g
  obtain ⟨b, rfl⟩ := planeEquiv.surjective x
  rw [← map_mul, ← map_mul, mul_comm]

theorem plane_inner (g x : evenSO 0 true ℂ) : g.val * x.val * g.val⁻¹ = x.val := by
  change (g * x * g⁻¹).val = _
  rw [plane_comm g, mul_inv_cancel_right]

variable {φ ψ : ComplexWeil →* evenSO 0 true ℂ}

theorem conjugateIn_plane_iff : ConjugateIn (evenSO 0 true ℂ) φ ψ ↔ ψ = φ := by
  constructor
  · rintro ⟨g, hg, hc⟩
    exact MonoidHom.ext fun z => Subtype.ext ((hc z).trans (plane_inner ⟨g, hg⟩ (φ z)))
  · rintro rfl
    exact ConjugateIn.refl _

/-- The full orthogonal orbit consists precisely of a character and its inverse. -/
theorem conjugateIn_plane_orthogonal_iff : ConjugateIn (evenO 0 true ℂ) φ ψ ↔
    ψ = φ ∨ ∀ z, ψ z = (φ z)⁻¹ := by
  constructor
  · rintro ⟨a, ha, hc⟩
    rcases epsilon_cover 0 true ℂ ⟨a, ha⟩ with ⟨g, hg⟩ | ⟨g, hg⟩
    · left
      have he : a = g.val := congrArg Subtype.val hg
      subst a
      exact MonoidHom.ext fun z => Subtype.ext ((hc z).trans (plane_inner g (φ z)))
    · right
      have he : a = outerReflection 0 * g.val := by
        rw [outerReflection_eq_reflection]
        exact congrArg Subtype.val hg
      intro z
      apply Subtype.ext
      rw [hc, he, ← evenReflect_plane, coe_evenReflect]
      calc
        _ = outerReflection 0 * (g.val * (φ z).val * g.val⁻¹) * (outerReflection 0)⁻¹ := by group
        _ = _ := by rw [plane_inner]
  · rintro (rfl | h)
    · exact ConjugateIn.refl _
    · refine ⟨outerReflection 0, outerReflection_mem 0, fun z => ?_⟩
      rw [h, ← evenReflect_plane, coe_evenReflect]

theorem IsEvenParameter.eq_plane (hD : EvenPrincipalSeriesDisjointStatement 0)
    {π : HilbertRepresentation.{0,w} (evenSO 0 true ℂ)} (h : IsEvenParameter 0 π φ)
    (h' : IsEvenParameter 0 π ψ) : ψ = φ :=
  conjugateIn_plane_iff.mp (h.conjugateIn hD h')

/-- With the torus identification, the parameter of the plane is the inducing character. -/
theorem isEvenParameter_plane_iff {π : HilbertRepresentation.{0,w} (evenSO 0 true ℂ)} :
    IsEvenParameter 0 π φ ↔
      ∃ d : Fin 1 → Langlands.LocalFactor.Archimedean.ComplexCharacterData,
        IsUnitary (dataCharacter d) ∧ IsUnitaryEquivalent π (evenPrincipalSeries 0 d) ∧
        ∀ z, planeUnit (φ z) = (d 0).character z := by
  constructor
  · rintro ⟨d, hd, he, hc⟩
    refine ⟨d, hd, he, fun z => ?_⟩
    rw [conjugateIn_plane_iff.mp hc, evenParameter_plane, planeUnit_planeDiagonal]
    rfl
  · rintro ⟨d, hd, he, hc⟩
    refine ⟨d, hd, he, conjugateIn_plane_iff.mpr (MonoidHom.ext fun z => ?_)⟩
    rw [evenParameter_plane, ← planeDiagonal_planeUnit (φ z), hc]
    rfl

end Plane

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
