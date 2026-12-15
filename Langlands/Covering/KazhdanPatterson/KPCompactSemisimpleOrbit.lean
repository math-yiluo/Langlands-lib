import Langlands.Covering.KazhdanPatterson.KPSemisimplePatch
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.BaseChange.TwistedCharacter.SemisimpleMatrixConjugacy

/-! # Semisimple units in the closure of conjugates of a compact matrix set -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set HarmonicAnalysis UnitConjugation _root_.Polynomial

section
variable {F : Type} [Field F] {r : ℕ}
local notation "MatR" => Matrix (Fin r) (Fin r) F

theorem kpSemisimpleToLin {a : MatR} (h : (_root_.Algebra.lmul F MatR a).IsSemisimple) :
    Module.End.IsSemisimple a.toLin' := by
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
  change aeval (Matrix.toLinAlgEquiv'.toAlgHom a) _ = 0
  rw [aeval_algHom_apply]
  have he : aeval a (minpoly F (_root_.Algebra.lmul F MatR a)) = 0 := by
    apply _root_.Algebra.lmul_injective (R := F)
    rw [← aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [he,map_zero]

variable [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]

private theorem charpoly_of_saturation_closure {S : Set MatR} (hS : IsCompact S)
    {b : MatR} (hb : b ∈ closure (conjugationSaturation S)) :
    ∃ a ∈ S, a.charpoly = b.charpoly := by
  let c (x : MatR) (k : ℕ) := x.charpoly.coeff k
  have hc : Continuous c := continuous_pi fun k => BaseChange.continuous_matrix_charpoly_coeff k
  have h : c b ∈ c '' S := by
    refine closure_minimal ?_ ((hS.image hc).isClosed.preimage hc) hb
    intro y hy
    obtain ⟨u,a,ha,rfl⟩ := mem_conjugationSaturation_iff.mp hy
    refine ⟨a,ha,?_⟩
    unfold c
    rw [Matrix.charpoly_mul_comm,← mul_assoc,Units.inv_mul,one_mul]
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,Polynomial.ext (congrFun he)⟩
end

/-- A semisimple unit in the closure of the conjugates of a compact set occurs
in the closure of a single orbit from that set. -/
def KPCompactSemisimpleOrbitStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ), 0 < r →
    ∀ S : Set (Matrix (Fin r) (Fin r) F), IsCompact S → ∀ b : GeneralLinear r F,
      (_root_.Algebra.lmul F _ b.val).IsSemisimple →
      b.val ∈ closure (conjugationSaturation S) →
      ∃ a ∈ S, b.val ∈ closure (range fun u : GeneralLinear r F => conjugationHomeomorph u a)

set_option maxHeartbeats 800000 in
theorem kpCompactSemisimpleOrbit : KPCompactSemisimpleOrbitStatement := by
  intro F _ _ _ _ _ r hr S hS b hs hb
  let R := Matrix (Fin r) (Fin r) F
  have : NeZero r := ⟨hr.ne'⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  have : IsModuleTopology F R := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : NormedRing R := BaseChange.finiteAlgebraNormedRing F R
  let : NormedAlgebra F R := BaseChange.finiteAlgebraNormedAlgebra F R
  have : IsSemisimpleRing (Module.End F (Fin r → F)) := IsSemisimpleRing.moduleEnd F _
  have : IsSemisimpleRing R := Matrix.toLinAlgEquiv'.symm.toRingEquiv.isSemisimpleRing
  obtain ⟨a,ha,hc⟩ := charpoly_of_saturation_closure hS hb
  obtain ⟨t,ht,hst⟩ := kpSemisimpleInClosure F a
  have hta : t ∈ closure (conjugationSaturation {a}) := by
    refine closure_mono ?_ ht
    rintro _ ⟨u,rfl⟩
    exact mem_conjugationSaturation_iff.mpr ⟨u,a,rfl,rfl⟩
  obtain ⟨a',ha',hc'⟩ := charpoly_of_saturation_closure isCompact_singleton hta
  rw [mem_singleton_iff] at ha'
  subst a'
  have htb : t.charpoly = b.val.charpoly := hc'.symm.trans hc
  have hu : IsUnit t := by
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_eq_sign_charpoly_coeff,htb,
      ← Matrix.det_eq_sign_charpoly_coeff,← Matrix.isUnit_iff_isUnit_det]
    exact b.isUnit
  obtain ⟨w,rfl⟩ := hu
  obtain ⟨g,hg⟩ := BaseChange.semisimpleMatrix_conj_of_charpoly_eq (a := w) (b := b)
    (kpSemisimpleToLin hst) (kpSemisimpleToLin hs) htb
  refine ⟨a,ha,?_⟩
  rw [← hg]
  change conjugationHomeomorph g⁻¹ w.val ∈ _
  refine closure_minimal ?_ (isClosed_closure.preimage (conjugationHomeomorph g⁻¹).continuous) ht
  rintro _ ⟨v,rfl⟩
  exact subset_closure ⟨g⁻¹*v,conjugationHomeomorph_mul _ _ _⟩

end Langlands.KazhdanPatterson
