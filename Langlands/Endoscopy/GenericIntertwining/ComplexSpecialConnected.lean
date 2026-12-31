import Langlands.LinearAlgebra.ComplexOrthogonalMatrices
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanForms
import Langlands.Representation.RealReductive.DerivedPolynomialCentre
import Langlands.Representation.RealReductive.InducedRepresentation

/-! # Determinant-one hulls for the complex special orthogonal groups -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.QuadraticForm
open RealReductiveGroup
open scoped _root_.Matrix

variable {n : ℕ}

theorem connectedSpace_special (J : GeneralLinear n ℂ) (hs : J.val.IsSymm) :
    ConnectedSpace (special J) := by
  let f : special J → (Matrix (Fin n) (Fin n) ℂ) := fun x => x.val.val
  have hr : Set.range f = properMatrices J.val := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.property.1, congrArg Units.val (MonoidHom.mem_ker.mp x.property.2)⟩
    · rintro ⟨hA, hd⟩
      let u := Matrix.GeneralLinearGroup.mkOfDetNeZero A (hd ▸ one_ne_zero)
      exact ⟨⟨u, hA, MonoidHom.mem_ker.mpr (Units.ext hd)⟩, rfl⟩
  let := moduleNormedRing (Matrix (Fin n) (Fin n) ℂ)
  let := moduleNormedAlgebra (Matrix (Fin n) (Fin n) ℂ)
  have hf : Topology.IsEmbedding f := Langlands.LinearLieGroup.isEmbedding_coe_coe
  apply hf.toHomeomorph.connectedSpace_iff.mpr
  rw [hr, ← component_matrixIsometries _ hs (GeneralLinear.determinant J).ne_zero,
    ← isConnected_iff_connectedSpace]
  exact isConnected_connectedComponentIn_iff.mpr (one_mem_matrixIsometries _)

private theorem polynomial_det_sub_one (n : ℕ) :
    (fun x : Matrix (Fin n) (Fin n) ℂ => x.det - 1) ∈
      complexPolynomialFunctions (Matrix (Fin n) (Fin n) ℂ) := by
  let A := Matrix (Fin n) (Fin n) ℂ
  let B := complexPolynomialFunctions A
  have he (i j : Fin n) : (fun x : A => x i j) ∈ B := by
    let l : A →ₗ[ℝ] ℂ := { toFun x := x i j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
    exact ⟨dual_mem_polynomialFunctions (Complex.reLm.comp l),
      dual_mem_polynomialFunctions (Complex.imLm.comp l)⟩
  let M := Matrix.of fun i j => (⟨_, he i j⟩ : B)
  have h : (fun x : A => x.det) = M.det.val := by
    funext x
    let φ := (Pi.evalRingHom (fun _ : A => ℂ) x).comp B.subtype
    change x.det = φ M.det
    rw [RingHom.map_det]
    rfl
  exact B.sub_mem (show (fun x : A => x.det) ∈ B by rw [h]; exact M.det.property) B.one_mem

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup (Matrix (Fin n) (Fin n) ℂ) G)
  (h : R.toUnits.range = R.hull ⊓ GeneralLinear.determinant.ker)

/-- Cut the polynomial hull by the real and imaginary parts of the equation `det = 1`.
The embedding and Cartan involution stay unchanged. -/
def detOneGroup (h : R.toUnits.range = R.hull ⊓ GeneralLinear.determinant.ker) :
    RealReductiveGroup (Matrix (Fin n) (Fin n) ℂ) G :=
  { R with
    equations := insert (fun x : (Matrix (Fin n) (Fin n) ℂ) => (x.det - 1).re)
      (insert (fun x : (Matrix (Fin n) (Fin n) ℂ) => (x.det - 1).im) R.equations)
    equations_le := by
      intro p hp
      rcases hp with rfl | rfl | hp
      · exact (polynomial_det_sub_one n).1
      · exact (polynomial_det_sub_one n).2
      · exact R.equations_le hp
    hull := R.toUnits.range
    mem_hull := by
      intro u
      rw [h, Subgroup.mem_inf, MonoidHom.mem_ker, Units.ext_iff, R.mem_hull]
      simp only [Set.forall_mem_insert]
      change (_ ∧ u.val.det = 1) ↔ _
      refine ⟨fun ⟨ha, hb⟩ => ⟨?_, ?_, ha⟩, fun ⟨hr, hi, ha⟩ => ⟨ha, ?_⟩⟩
      · simp [hb]
      · simp [hb]
      · exact sub_eq_zero.mp (Complex.ext hr hi)
    dagger_mem_hull := by
      rintro _ ⟨g, rfl⟩
      exact R.dagger_mem_range g
    range_le := le_rfl
    isOpen_range := by simp }

/-- A nondegenerate symmetric form over the complex numbers has connected
special orthogonal group. The determinant-one model thus has connected real points. -/
theorem detOneGroup_connected (J : GeneralLinear n ℂ) (hs : J.val.IsSymm)
    (hJ : R.hull = isometries J) : (detOneGroup R h).IsConnectedRealPoints := by
  have hc : ConnectedSpace (detOneGroup R h).hull := by
    change ConnectedSpace R.toUnits.range
    rw [h, hJ]
    exact connectedSpace_special J hs
  refine ⟨rfl, ?_⟩
  intro p _ hp u hu
  exact hp ⟨u, hu⟩ (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-- Retain the split subspace and chamber when cutting down the hull. -/
def detOnePair (h : R.toUnits.range = R.hull ⊓ GeneralLinear.determinant.ker)
    (P : ParabolicPair R) : ParabolicPair (detOneGroup R h) :=
  ⟨P.splitPart, P.splitPart_le, P.dagger_eq, P.commute, P.mem_splitPart, P.regular,
   P.regular_mem, P.regular_spec⟩

set_option maxHeartbeats 1800000 in
theorem detOnePair_normalizedInduction (P : ParabolicPair R)
    (δ : HilbertRepresentation P.zeroLeviSubgroup) (ν : P.ComplexDual) :
    (detOnePair R h P).normalizedInduction δ ν = P.normalizedInduction δ ν := rfl

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
