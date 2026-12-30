import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.Endoscopy.Weighted.FacetLeviInclusion
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.FacetSubgroupCarryInputs
import Langlands.Endoscopy.Weighted.FacetToralApartment

/-! # The rational subgroup apartment from toral descent and detection -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace SubgroupApartment

open PositionDescent

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {M : Chart S P}

local notation "Ω" => SeparableClosure F

/-- Restrict the inequalities defining a tame position along an equivariant
linear map. Finitely many characters suffice on the toral summand. -/
theorem presentation {t : Transport R k} (hC : C.Realizes t) {v : ToralPoint D ℚ}
    (hv : TamePoint (ringChar k) v)
    (j : Additive (lieKernel M.G Ω) →ₗ[Ω] Additive (lieKernel C.G Ω))
    (hj : ∀ (σ : Gal(Ω/F)) Y, j (σ • Y) = σ • j Y) :
    M.HasTamePresentation (fun d Y => C.splitBound v d (j Y)) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := D.X)
  let q : s ⊕ R → ℚ := Sum.elim (fun _ => 0) (fun b => v (D.datum.root b))
  let e := C.expand.symm.toLinearMap.comp j
  let X := (LinearMap.fst Ω (ToralPoint D Ω) (R → Ω)).comp e
  let Z := (LinearMap.snd Ω (ToralPoint D Ω) (R → Ω)).comp e
  let f : s ⊕ R → Additive (lieKernel M.G Ω) →ₗ[Ω] Ω := Sum.elim
    (fun a => (LinearMap.applyₗ' Ω a.val : ToralPoint D Ω →ₗ[Ω] Ω).comp X)
    (fun b => (LinearMap.proj b : (R → Ω) →ₗ[Ω] Ω).comp Z)
  refine ⟨s ⊕ R, inferInstance, q, f, ?_, ?_, ?_⟩
  · rintro (a | b)
    · simpa only [q, Sum.elim_inl, map_zero] using hv 0
    · exact hv _
  · intro Y hY
    have hfixed : ∀ σ ∈ B.tameField.fixingSubgroup, σ • j Y = j Y := by
      intro σ hσ
      rw [← hj, hY σ hσ]
    obtain ⟨h₁, h₂⟩ := coords_mem_of_fixed hC hfixed
    rintro (a | b)
    · exact h₁ a.val
    · exact h₂ b
  · intro d Y
    change C.splitBound v d (j Y) ↔ _
    rw [Chart.splitBound, toral_bound_iff hs]
    constructor
    · rintro ⟨ht, hr⟩ (a | b)
      · simp only [q, Sum.elim_inl, sub_zero]
        exact ht a.val (Finset.mem_coe.mpr a.property)
      · exact hr b
    · intro hall
      refine ⟨fun a ha => ?_, fun b => hall (Sum.inr b)⟩
      have e := hall (Sum.inl ⟨a, Finset.mem_coe.mp ha⟩)
      simp only [q, Sum.elim_inl, sub_zero] at e
      exact e

/-- Pullback to the subgroup by the differential followed by the inverse
rational translate commutes with the absolute Galois group. -/
theorem pullback_galois (i : M.G ⟶ C.G) (n : rationalPoints C.G)
    (σ : Gal(Ω/F)) (Y : Additive (lieKernel M.G Ω)) :
    C.geometricAdjoint n⁻¹ (Lie.targetMapLinear i Ω (σ • Y)) =
      σ • C.geometricAdjoint n⁻¹ (Lie.targetMapLinear i Ω Y) := by
  rw [Chart.Restricts.map_galois (j := i)]
  simp only [Chart.geometricAdjoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    smul_adjoint]
  exact congrArg (fun b => adjoint C.G Ω b (σ • Lie.targetMapLinear i Ω Y))
    (smul_rational C.G n⁻¹ σ).symm

/-- The inverse rational translate pulls the original bounds back to the
subgroup filtration conjugated by the given geometric point. -/
theorem pullback_iff {g : GeometricLie.Points Ω C.G} {h : S ⊆ R} {i : M.G ⟶ C.G}
    (hi : (C.rechart g).Restricts M h i) {v : ToralPoint D ℚ} {n : rationalPoints C.G}
    {a : GeometricLie.Points Ω M.G}
    (ha : ∀ (d : ℚ) (X : Additive (lieKernel C.G Ω)), (C.rechart g).splitBound v d
      (adjoint C.G Ω (a ≫ i.hom.hom) (C.geometricAdjoint n X)) ↔ C.splitBound v d X)
    (d : ℚ) (Y : Additive (lieKernel M.G Ω)) :
    M.splitBound v d (adjoint M.G Ω a Y) ↔
      C.splitBound v d (C.geometricAdjoint n⁻¹ (Lie.targetMapLinear i Ω Y)) := by
  rw [← hi.splitBound_map_iff, SplitExistence.targetMapLinear_adjoint, ← ha,
    ← Module.End.mul_apply (C.geometricAdjoint n), ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply]
  rfl

end SubgroupApartment

/-- Two single-group inputs suffice for rational motion into a changed
subgroup apartment. -/
def FacetSubgroupApartmentReductionStatement : Prop :=
  FacetToralDetectionStatement.{i,x,y,r,u} → FacetToralDescentStatement.{i,x,y,r,u} →
    FacetSubgroupApartmentStatement.{i,x,y,r,u}

open SubgroupApartment in
/-- Descend the restricted filtration and detect the ambient apartment by
the common toral lattice. -/
theorem facetSubgroupApartmentReduction : FacetSubgroupApartmentReductionStatement.{i,x,y,r,u} := by
  intro hD hT D R S U k _ _ N hp hr F _ _ _ _ A B P C M W t hn ht g _ s hs h i hi hM v r hv n hex
  obtain ⟨a, ha⟩ := hex
  let Ω := SeparableClosure F
  have ha' : ∀ d X, (C.rechart g).splitBound v d
      (adjoint C.G Ω (a ≫ i.hom.hom) (C.geometricAdjoint n X)) ↔ C.splitBound v d X := by
    intro d X
    have e := ha d X
    rw [map_mul, Module.End.mul_apply] at e
    exact e
  let j := (C.geometricAdjoint n⁻¹).comp (Lie.targetMapLinear i Ω)
  have hj : ∀ (σ : Gal(Ω/F)) Y, j (σ • Y) = σ • j Y := pullback_galois i n
  let L := fun d Y => M.splitBound v d (adjoint M.G Ω a Y)
  have hL : ∀ d Y, L d Y ↔ C.splitBound v d (j Y) := pullback_iff hi ha'
  have hstable : ∀ (σ : Gal(Ω/F)) d Y, L d (σ • Y) ↔ L d Y := by
    intro σ d Y
    rw [hL, hL, hj]
    exact ht.position_iff.mp hv.1 σ d _
  have htame : M.HasTamePresentation L := by
    rw [show L = (fun d Y => C.splitBound v d (j Y)) from funext fun d => funext fun Y =>
      propext (hL d Y)]
    exact presentation ht hv.2.1 j hj
  obtain ⟨tM, _, htM⟩ := subsystemTransportStatement hs hi
  have he := hn.rechart g
  obtain ⟨m, hm⟩ := hT hp hr (he.restrict hi) htM hM v hv.2.1 a hstable htame
  let b := Lie.affineMap C.G (Algebra.ofId F Ω)
    (AffineWeil.sectionsCoeffEquiv F C.G (rationalPoints.map i m⁻¹))
  let z := (a ≫ i.hom.hom) * b
  have hz : ∀ X : ToralPoint D Ω,
      (∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F Ω (X χ)) →
      (C.rechart g).splitBound v 0 (adjoint C.G Ω z ((C.rechart g).expand (X, 0))) := by
    intro X hX
    have e := (hi.splitBound_map_iff v 0 _).mpr (hm X hX)
    have hz0 : insertRoots h (0 : S → Ω) = 0 := by
      funext a
      simp [insertRoots]
    have htor := hi.expand X 0
    rw [hz0] at htor
    rw [SplitExistence.targetMapLinear_adjoint,
      Chart.targetMapLinear_geometricAdjoint (C := C.rechart g) (L := M) i m⁻¹,
      htor] at e
    rw [show z = (a ≫ i.hom.hom) * b from rfl, map_mul, Module.End.mul_apply]
    exact e
  obtain ⟨w, hw⟩ := hD hp hr he v z hz
  refine ⟨w, m, fun d X => ?_⟩
  rw [← hw]
  change (C.rechart g).splitBound v d (adjoint C.G Ω z
    (C.geometricAdjoint (rationalPoints.map i m * n) X)) ↔ _
  rw [show z = (a ≫ i.hom.hom) * b from rfl, map_mul, Module.End.mul_apply]
  change (C.rechart g).splitBound v d (adjoint C.G Ω (a ≫ i.hom.hom)
    (C.geometricAdjoint (rationalPoints.map i m⁻¹)
      (C.geometricAdjoint (rationalPoints.map i m * n) X))) ↔ _
  rw [← Module.End.mul_apply (C.geometricAdjoint (rationalPoints.map i m⁻¹)),
    ← map_mul, map_inv, inv_mul_cancel_left]
  exact ha' d X

end Langlands.Endoscopy.Weighted.Facet
