import Langlands.BaseChange.Unitary.SimilitudeRingTransport
import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.Unitary.SimilitudeSatake
import Langlands.LocalField.ContinuousIntegerTransport

/-! # Equivalences of similitude groups from changes of local coordinates -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
open Langlands.Shimura Topology MeasureTheory
namespace Langlands.BaseChange.Unitary

variable {S T : Type*} [CommRing S] [CommRing T] [TopologicalSpace S] [TopologicalSpace T]
  {n : ℕ} (C : SimilitudeModel S n) (E : SimilitudeModel T n)

/-- An isomorphism of the two multiplier and coefficient diagrams, identifying
local factors by topological field isomorphisms. -/
structure SimilitudeCoordinateEquiv where
  mult : S ≃+* T
  contMult : Continuous mult
  contMult' : Continuous mult.symm
  coeff : C.M ≃+* E.M
  contCoeff : Continuous coeff
  contCoeff' : Continuous coeff.symm
  scalar (s : S) : coeff (C.scalar s) = E.scalar (mult s)
  conjugation (x : C.M) : coeff (C.unitary.coefficientConjugation x) =
    E.unitary.coefficientConjugation (coeff x)
  index : E.unitary.W ≃ C.unitary.W
  component (w : E.unitary.W) : C.unitary.B (index w) ≃+* E.unitary.B w
  contComponent (w) : Continuous (component w)
  contComponent' (w) : Continuous (component w).symm
  eval (w) (x : C.M) : coeff x w = component w (x (index w))

namespace SimilitudeCoordinateEquiv
variable {C E} (e : SimilitudeCoordinateEquiv C E)

def matrices : C.unitary.R ≃+* E.unitary.R where
  toFun := C.unitary.mapCoefficients E.unitary e.coeff.toRingHom
  invFun := E.unitary.mapCoefficients C.unitary e.coeff.symm.toRingHom
  left_inv x := funext fun w => Matrix.ext fun i j =>
    congrFun (e.coeff.symm_apply_apply (fun k => x k i j)) w
  right_inv x := funext fun w => Matrix.ext fun i j =>
    congrFun (e.coeff.apply_symm_apply (fun k => x k i j)) w
  map_add' := map_add _
  map_mul' := map_mul _

theorem matrices_apply (x : C.unitary.R) (w : E.unitary.W) (i j : Fin n) :
    e.matrices x w i j = e.coeff (fun k => x k i j) w := rfl

theorem matrices_comp (x : C.unitary.R) (w : E.unitary.W) :
    e.matrices x w = (x (e.index w)).map (e.component w).toRingHom :=
  Matrix.ext fun i j => e.eval w (fun k => x k i j)

theorem matrices_scalar (s : S) : e.matrices (C.scalarMatrix s) = E.scalarMatrix (e.mult s) := by
  funext w i j
  simp only [matrices_apply, SimilitudeModel.scalarMatrix_apply]
  by_cases h : i = j
  · simp [h, e.scalar]
  · simp only [h, ite_false]
    exact congrFun (map_zero e.coeff) w

def ambient : C.H ≃* E.H := Units.mapEquiv e.matrices.toMulEquiv

/-- Change coordinates on the similitude group including the multiplier. -/
def group : C.G ≃ₜ* E.G := by
  let h : C.M ≃ₜ E.M := ⟨e.coeff.toEquiv, e.contCoeff, e.contCoeff'⟩
  exact C.adjoint.similitudesHomeomorphOfRingEquivs E.adjoint e.matrices e.mult
    (C.map_adjoint E e.coeff.toRingHom e.conjugation) e.matrices_scalar
    (C.unitary.isClosedEmbedding_mapCoefficients E.unitary e.coeff.toRingHom h.isClosedEmbedding).continuous
    (E.unitary.isClosedEmbedding_mapCoefficients C.unitary e.coeff.symm.toRingHom h.symm.isClosedEmbedding).continuous
    e.contMult e.contMult'

theorem matrixUnit (g : C.G) : E.matrixUnit (e.group g) = e.ambient (C.matrixUnit g) := rfl

theorem multiplier (g : C.G) : E.multiplier (e.group g) =
    Units.mapEquiv e.mult.toMulEquiv (C.multiplier g) := rfl

theorem linearMatrix (g : C.G) (i j : Fin n) :
    E.linearMatrix (e.group g) i j = e.coeff (C.linearMatrix g i j) := rfl

theorem regular (g : C.G) : E.IsRegularSemisimple (e.group g) ↔ C.IsRegularSemisimple g := by
  change (∀ w, (e.matrices (C.matrixUnit g).val w).charpoly.Separable) ↔ _
  simp only [matrices_comp, Matrix.charpoly_map, Polynomial.separable_map]
  exact (e.index.surjective.forall (p := fun w => ((C.matrixUnit g).val w).charpoly.Separable)).symm

theorem integral (x : C.unitary.R) : e.matrices x ∈ E.unitary.order ↔ x ∈ C.unitary.order := by
  have h (w : E.unitary.W) (i j : Fin n) : e.matrices x w i j ∈ (E.unitary.localData w).Integers ↔
      x (e.index w) i j ∈ (C.unitary.localData (e.index w)).Integers := by
    rw [matrices_apply, e.eval]
    exact (LocalFieldData.mem_integers_iff_of_continuous_ringEquiv _ _ (e.component w)
      (e.contComponent w) (e.contComponent' w) _).symm
  exact (forall_congr' fun w => forall_congr' fun i => forall_congr' (h w i)).trans
    (e.index.surjective.forall (p := fun w => ∀ i j, x w i j ∈ (C.unitary.localData w).Integers)).symm

theorem mem_T (g : C.G) : e.group g ∈ E.T ↔ g ∈ C.T := by
  rw [E.mem_T_iff, C.mem_T_iff]
  exact ⟨fun h i j hij => e.coeff.injective ((h hij).trans (map_zero e.coeff).symm),
    fun h i j hij => (congrArg e.coeff (h hij)).trans (map_zero e.coeff)⟩

theorem mem_N (g : C.G) : e.group g ∈ E.N ↔ g ∈ C.N := by
  change ((E.linearMatrix (e.group g)).val.IsUpperTriangular ∧
    ∀ i, E.linearMatrix (e.group g) i i = 1) ↔
    ((C.linearMatrix g).val.IsUpperTriangular ∧ ∀ i, C.linearMatrix g i i = 1)
  exact and_congr
    ⟨fun h i j hij => e.coeff.injective ((h hij).trans (map_zero e.coeff).symm),
      fun h i j hij => (congrArg e.coeff (h hij)).trans (map_zero e.coeff)⟩
    ⟨fun h i => e.coeff.injective ((h i).trans (map_one e.coeff).symm),
      fun h i => (congrArg e.coeff (h i)).trans (map_one e.coeff)⟩

section Level
variable [IsTopologicalRing S] [T2Space S] [IsTopologicalRing T] [T2Space T] [NeZero n]

theorem mem_K (g : C.G) : e.group g ∈ E.K.subgroup ↔ g ∈ C.K.subgroup :=
  and_congr (e.integral (C.matrixUnit g).val) (e.integral (C.matrixUnit g)⁻¹.val)

end Level

theorem conj_iff (h x y : C.H) :
    MulAut.conj (e.ambient h) (e.ambient x) = e.ambient y ↔ MulAut.conj h x = y := by
  simp only [MulAut.conj_apply, ← map_inv, ← map_mul, e.ambient.injective.eq_iff]

theorem stable (g x : C.G) : E.IsStablyConjugate (e.group g) (e.group x) ↔
    C.IsStablyConjugate g x := by
  unfold SimilitudeModel.IsStablyConjugate
  rw [e.multiplier, e.multiplier, (Units.mapEquiv e.mult.toMulEquiv).injective.eq_iff,
    e.matrixUnit, e.matrixUnit]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h, rfl⟩ := e.ambient.surjective y
    exact ⟨h, (e.conj_iff _ _ _).mp hy⟩
  · rintro ⟨h, hh⟩
    exact ⟨_, (e.conj_iff h _ _).mpr hh⟩

end SimilitudeCoordinateEquiv
end Langlands.BaseChange.Unitary
