import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDual
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviTempered
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealGLWeil
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
import Langlands.Endoscopy.Real.TemperedParameter.EvenCocycle
import Langlands.Endoscopy.Real.TemperedParameter.Presentation

/-! # Real even orthogonal Levi parameters

The discriminant label `η` in `evenStandard` corresponds to the split flag
label `!η`. The connected coordinate retains the action of the Weil group,
and a full orthogonal conjugacy may also act by the middle reflection.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.RealLevi

open Langlands.Weil.Archimedean Langlands.RealReductive MeasureTheory
open Langlands.Endoscopy.Real Langlands.Endoscopy.Real.TemperedParameter
open Langlands.Endoscopy.Parameter ClassicalForm ClassicalAdjoint ArchimedeanGLFactor
open ClassicalTits ClassicalWeight MatrixWeight
open ArchimedeanClassical (component)
open SplitBC (cutLabel)
open scoped _root_.Matrix Classical

universe w
variable {m : ℕ} {η : Bool}

/-- The connected dual group in the anti-diagonal basis. -/
def evenInclusion (m : ℕ) (η : Bool) : (evenStandard m η).Dual →* EvenGL m :=
  (EvenCoordinates.mat m).comp (EvenOrthogonal.dual m).subtype

theorem evenInclusion_mem (x : (evenStandard m η).Dual) :
    evenInclusion m η x ∈ group .even (m+1) := EvenCoordinates.mat_mem m x

theorem evenInclusion_outer (a : ℤˣ) (x : (evenStandard m η).Dual) :
    evenInclusion m η ((evenStandard m η).dualOuter a x) =
      evenAction (decide (a = 1)) (evenInclusion m η x) := by
  have h : evenInclusion m η ((evenStandard m η).dualOuter a x) =
      EvenCoordinates.mat m (EvenOrthogonal.component m 1 a) *
        EvenCoordinates.mat m (x : EvenOrthogonal.dual m).val *
        (EvenCoordinates.mat m (EvenOrthogonal.component m 1 a))⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]
    rfl
  rw [h]
  by_cases ha : a = 1
  · subst a
    simp [evenAction]
    rfl
  · have hc : EvenOrthogonal.component m (1 : ℂˣ) a = EvenOrthogonal.epsilon m 1 := by
      simp [EvenOrthogonal.component, ha]
    rw [hc]
    apply Units.ext
    rw [EvenCoordinates.epsilon_conj, evenAction_val]
    simp only [ha, decide_false]
    rfl

theorem evenInclusion_weil (w : RealWeil) (x : (evenStandard m η).Dual) :
    evenInclusion m η ((evenStandard m η).weilAction w x) =
      evenComponent (!η) component w (evenInclusion m η x) := by
  rw [StandardClassical.weilAction, MonoidHom.comp_apply, evenInclusion_outer,
    EvenCoordinates.discriminant, evenComponent]
  change _ = if (if w.parity then (-1 : ℂˣ) else 1) = 1 then _ else _
  cases η <;> cases w.parity <;> simp [EvenCoordinates.sign, evenAction]

/-- The connected coordinate in the matrix type of an even flag. -/
abbrev evenImage (ψ : StandardParameter (evenStandard m η)) (w : RealWeil) : EvenGL m :=
  EvenCoordinates.left ψ w

theorem evenImage_cocycle (ψ : StandardParameter (evenStandard m η)) (w v : RealWeil) :
    evenImage ψ (w * v) = evenImage ψ w * evenComponent (!η) component w (evenImage ψ v) := by
  have hp : (ψ.sectionMap.val w).right = w := DFunLike.congr_fun ψ.sectionMap.property w
  change evenInclusion m η (ψ.sectionMap.val (w * v)).left = _
  rw [map_mul, SemidirectProduct.mul_left, hp, map_mul, evenInclusion_weil]
  rfl

theorem evenImage_related {ψ ψ' : StandardParameter (evenStandard m η)} {a : ℤˣ}
    (h : StandardClassical.Related ψ.sectionMap ψ'.sectionMap a) :
    ∃ g ∈ group .even (m+1), ∀ w, evenImage ψ' w =
      g * evenAction (decide (a = 1)) (evenImage ψ w) * evenComponent (!η) component w g⁻¹ := by
  obtain ⟨x, hx⟩ := h
  refine ⟨_, evenInclusion_mem x, fun w => ?_⟩
  rw [← map_inv, ← evenInclusion_weil, map_inv, map_inv, eq_mul_inv_iff_mul_eq]
  have e := congrArg (evenInclusion m η) (hx w)
  rw [map_mul, map_mul, evenInclusion_outer] at e
  exact e.symm

variable (c : EvenOrthogonal.Cuts m)
    (φ : ∀ i : c.widen.ends, LRep .archimedean RealWeil (c.widen.width i))
    (ψ : StandardParameter (evenStandard (m - c.last) η))

/-- Standard matrix coordinate of the Levi parameter over the real Weil group. -/
def realEvenAssembly : ClassicalAdjoint.Parameter (evenLevel c (!η))
    (if !η then .split else .orthogonal) component :=
  evenAssembly c (!η) component (fun i => (φ i).val) (evenImage ψ)
    (fun i => (φ i).property.2.1) (evenCocycle ψ).continuous (evenCocycle ψ).dual
    (evenImage_cocycle ψ)

theorem realEvenAssembly_bounded (hb : ∀ i, TemperedL (φ i)) :
    (realEvenAssembly c φ ψ).Bounded :=
  evenAssembly_bounded c (!η) component (fun i => (φ i).val) (evenImage ψ)
    (fun i => (φ i).property.2.1) (evenCocycle ψ).continuous (evenCocycle ψ).dual
    (evenImage_cocycle ψ) hb (evenCocycle ψ).bounded

/-- A change of GL bases and a related residual section give conjugate
parameters after the same component acts in the ambient dual group. -/
theorem realEvenAssembly_related
    (φ' : ∀ i : c.widen.ends, LRep .archimedean RealWeil (c.widen.width i))
    (ψ' : StandardParameter (evenStandard (m - c.last) η))
    (a : c.widen.Blocks ℂ) {b : ℤˣ}
    (ha : ∀ i w, (φ' i).val w = a i * (φ i).val w * (a i)⁻¹)
    (he : StandardClassical.Related ψ.sectionMap ψ'.sectionMap b) :
    ∃ u ∈ group .even (m+1),
      Blocks (fun i => restrict (evenLevel c (!η)) (weight .even (m+1) i)) false u.val ∧
      ∀ w, (realEvenAssembly c φ' ψ').toFun w =
        u * evenAction (decide (b = 1)) ((realEvenAssembly c φ ψ).toFun w) *
          evenComponent (!η) component w u⁻¹ := by
  obtain ⟨g, hg, eg⟩ := evenImage_related he
  refine ⟨_, evenDualMatrix_dual c a hg, evenDualMatrix_blocks c (!η) a hg, fun w => ?_⟩
  change evenDualMatrix c (fun i => (φ' i).val w, evenImage ψ' w) =
    evenDualMatrix c (a,g) * evenAction _ (evenDualMatrix c (fun i => (φ i).val w, evenImage ψ w)) *
      evenComponent (!η) component w (evenDualMatrix c (a,g))⁻¹
  rw [evenAction_matrix, ← map_inv, Prod.inv_mk, evenComponent_matrix, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext (funext fun i => ha i w) (eg w))

variable (η) in
/-- Compatibility with the actual Hilbert factors of the real special orthogonal Levi. -/
def IsEvenLeviParameter (π : HilbertRepresentation.{0,w}
    (specialFlag m (!η) ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
      (evenPerm_widen m (!η) c)).pair.leviSubgroup)
    (Φ : ClassicalAdjoint.Parameter (evenLevel c (!η))
      (if !η then .split else .orthogonal) component) : Prop :=
  ∃ (τ : ∀ i : c.widen.ends, HilbertRepresentation.{0,w} (GL (Fin (c.widen.width i)) ℝ))
    (σ : HilbertRepresentation.{0,w} (evenSO (m - c.last) (!η) ℝ))
    (φ : ∀ i : c.widen.ends, LRep .archimedean RealWeil (c.widen.width i))
    (ψ : StandardParameter (evenStandard (m - c.last) η)),
    IsHilbertBlockModel _ _ (evenLeviEquiv c (!η) (isPositive_ofStar_realMatrix _)
      (fun _ a => star_trivial a)) π τ σ ∧
    (∀ i, IsIrreducibleUnitaryTempered (glReal (c.widen.width i)) (τ i) ∧
      IsRealMatrixParameter (τ i) (φ i)) ∧
    IsIrreducibleUnitaryTempered (specialReal (m - c.last) (!η)) σ ∧
    IsEvenParameter (m - c.last) η σ ψ ∧ Φ = realEvenAssembly c φ ψ

theorem IsEvenLeviParameter.bounded {π : HilbertRepresentation.{0,w}
    (specialFlag m (!η) ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
      (evenPerm_widen m (!η) c)).pair.leviSubgroup}
    {Φ : ClassicalAdjoint.Parameter (evenLevel c (!η))
      (if !η then .split else .orthogonal) component}
    (h : IsEvenLeviParameter η c π Φ) : Φ.Bounded := by
  obtain ⟨_, _, φ, ψ, _, hφ, _, _, rfl⟩ := h
  exact realEvenAssembly_bounded c φ ψ (fun i => (hφ i).2.tempered)

theorem exists_isEvenLeviParameter (hGL : TemperedGLParameterStatement.{w})
    (hE : ExistenceStatement.{w})
    (π : HilbertRepresentation.{0,w}
      (specialFlag m (!η) ℝ (isPositive_ofStar_realMatrix _) (cutLabel .sp c.widen)
        (evenPerm_widen m (!η) c)).pair.leviSubgroup)
    (hπu : π.IsUnitary) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialRealLevi m (!η) c).zeroGroup]
    [BorelSpace (specialRealLevi m (!η) c).zeroGroup]
    (μ : Measure (specialRealLevi m (!η) c).zeroGroup) [μ.IsHaarMeasure]
    (hπ : IsTempered (specialRealLevi m (!η) c) π μ) :
    ∃ Φ, IsEvenLeviParameter η c π Φ ∧ Φ.Bounded := by
  obtain ⟨τ, σ, hB, hτ, hσ⟩ := specialReal_exists_temperedBlocks c (!η) hGL π hπu hπi μ hπ
  choose φ hφ using fun i => exists_realMatrixParameter (hτ i).2
  let : MeasurableSpace (specialReal (m - c.last) (!η)).zeroGroup := borel _
  have : BorelSpace (specialReal (m - c.last) (!η)).zeroGroup := ⟨rfl⟩
  have := (specialReal (m - c.last) (!η)).locallyCompactSpace_zeroGroup
  obtain ⟨ψ, hψ⟩ := hE.2.1 _ η σ Measure.haar hσ.2.1 hσ.1 (hσ.2.2 Measure.haar inferInstance)
  exact ⟨_, ⟨τ, σ, φ, ψ, hB, fun i => ⟨(hτ i).1, hφ i⟩, hσ, hψ, rfl⟩,
    realEvenAssembly_bounded c φ ψ (fun i => (hφ i).tempered)⟩

end Langlands.Endoscopy.GenericIntertwining.RealLevi
