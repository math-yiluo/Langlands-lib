import Langlands.Endoscopy.Classification.ProperLineCoverage
import Langlands.Weil.Local.AssemblyProof
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Continuity in both directions for Weil identifications -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w i g r o l f
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : PadicField.{f} p}
    {V : Type l} [Group V] [TopologicalSpace V]

namespace Index

/-- Countably many translates of compact inertia cover the local Weil group. -/
theorem weilSigmaCompact (F : PadicField.{u} p) : SigmaCompactSpace (localWeilGroup F) := by
  choose a ha using localDegree_surjective F
  let S := fun n => (fun z => z * a n) '' (localInertia F : Set (localWeilGroup F))
  have h (n) : IsCompact (S n) := (localInertia_isCompact F).image (continuous_mul_const _)
  have cover : ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    refine Set.mem_iUnion.mpr ⟨localDegree F z,z / a (localDegree F z),?_,div_mul_cancel _ _⟩
    change localDegree F (z / a (localDegree F z)) = 1
    rw [map_div,ha,div_eq_one.mpr rfl]
  rw [← isSigmaCompact_univ_iff,← cover]
  exact isSigmaCompact_iUnion_of_isCompact S h

private theorem both {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [T2Space A] [LocallyCompactSpace A] [SigmaCompactSpace A]
    (e : A ≃* localWeilGroup E) : Continuous e ↔ Continuous e.symm := by
  let := localWeilGroup_locallyCompactSpace E
  let := localWeilGroup_t2Space E
  let := weilSigmaCompact E
  exact ⟨fun h => e.toEquiv.continuous_symm_iff.mpr
      (e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective h),
    fun h => e.symm.toEquiv.continuous_symm_iff.mpr
      (e.symm.toMonoidHom.isOpenMap_of_sigmaCompact e.symm.surjective h)⟩

/-- Weil groups of all four families, including the quadratic kernel. -/
theorem continuous_weil_iff (G : Index (Quadratic (localWeilGroup F)))
    (e : G.Weil ≃* localWeilGroup E) : Continuous e ↔ Continuous e.symm := by
  let := localWeilGroup_locallyCompactSpace F
  let := localWeilGroup_t2Space F
  let := weilSigmaCompact F
  cases G with
  | unitary D n =>
    have hc : IsClosed (D.val.ker : Set (localWeilGroup F)) :=
      isClosed_eq D.property.1 continuous_const
    let := hc.locallyCompactSpace
    let := hc.sigmaCompactSpace
    exact both (A := D.val.ker) e
  | _ => exact both (A := localWeilGroup F) e

theorem continuous_weil_iff_along (G : Index (Quadratic (localWeilGroup F)))
    (j : localWeilGroup E ≃ₜ* V) (e : G.Weil ≃* V) : Continuous e ↔ Continuous e.symm := by
  let a := e.trans j.symm.toMulEquiv
  have ha := G.continuous_weil_iff a
  constructor
  · intro h
    have hc : Continuous a.symm := ha.mp (j.symm.continuous.comp h)
    have h' : Continuous (fun v => e.symm (j (j.symm v))) := hc.comp j.symm.continuous
    simpa only [j.apply_symm_apply] using h'
  intro h
  have hc : Continuous a := ha.mpr (h.comp j.continuous)
  have h' : Continuous (fun z => j (j.symm (e z))) := j.continuous.comp hc
  simpa only [j.apply_symm_apply] using h'

/-- The topological identification in the given algebraic coordinates. -/
def weilEquiv (G : Index (Quadratic (localWeilGroup F)))
    (j : localWeilGroup E ≃ₜ* V) (e : G.Weil ≃* V) (h : Continuous e.symm) :
    G.Weil ≃ₜ* V :=
  ⟨e,(G.continuous_weil_iff_along j e).mpr h,h⟩

end Index

namespace PacketTable.TensorCatalog
open CharacterPlane
variable {K : Option (Quadratic (localWeilGroup F))} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)}

/-- Use the continuity hypothesis in the direction needed for semisimplicity. -/
theorem lines_of_inverse (M : B.TensorCatalog ρ) (j : localWeilGroup E ≃ₜ* V)
    (hc : Continuous (M.weil (testIndex K) (field K)).symm) (hp : ∀ x, B.Presents x) :
    B.BoundedLines ρ :=
  M.boundedLines ((testIndex K).weilEquiv j _ hc).continuous hp

end PacketTable.TensorCatalog
end Langlands.Endoscopy.Classification
