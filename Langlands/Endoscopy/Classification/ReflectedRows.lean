import Langlands.Endoscopy.Classification.AuxiliaryCounts
import Langlands.Endoscopy.Classification.ConnectedRestrictionProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Freeness on spectral rows from a split connected restriction -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe g r

namespace LocalGroup
variable {L : LocalGroup.{g}} {π : L.Irr.{g,r}} (D : L.Reflection)

theorem Reflection.involutive : Function.Involutive D.c := by
  intro h
  apply Subtype.ext
  apply mul_left_cancel (a := D.ε)
  rw [← D.commute]
  apply mul_left_cancel (a := D.ε)
  rw [← mul_assoc, ← D.commute, mul_assoc, D.square, mul_one, ← mul_assoc, D.square, one_mul]

/-- If the connected constituent and its translate give the entire
restriction as a direct sum, they are inequivalent. -/
theorem ConnectedMember.moved (M : L.ConnectedMember π) (hi : L.identity.toSubgroup.index = 2)
    (hp : Tempered.ConjugatePieces L.identity.toSubgroup D.ε (L.model π).representation M.rep M.inc) :
    ¬ Nonempty (M.rep.Equiv (M.rep.comp D.c.toMulEquiv.toMonoidHom)) := by
  rintro ⟨e⟩
  let ρ := (L.model π).representation
  let j := M.inc.toLinearMap
  let F := j.coprod (ρ D.ε ∘ₗ j)
  let P := LinearEquiv.ofBijective F hp
  let E := e.toLinearEquiv
  let swap : M.V × M.V →ₗ[ℂ] M.V × M.V :=
    (E.toLinearMap.comp (LinearMap.snd ℂ M.V M.V)).prod
      (E.toLinearMap.comp (LinearMap.fst ℂ M.V M.V))
  let A := F ∘ₗ swap ∘ₗ P.symm.toLinearMap
  have a (x y : M.V) : A (F (x,y)) = F (E y, E x) := by
    change F (swap (P.symm (P (x,y)))) = _
    rw [P.symm_apply_apply]
    rfl
  have flip (x y : M.V) : ρ D.ε (F (x,y)) = F (y,x) := by
    change ρ D.ε (j x + ρ D.ε (j y)) = j y + ρ D.ε (j x)
    rw [map_add, ← Module.End.mul_apply, ← map_mul, D.square, map_one, Module.End.one_apply,
      add_comm]
  have act (h : L.identity.toSubgroup) (x y : M.V) :
      ρ h (F (x,y)) = F (M.rep h x, M.rep (D.c h) y) := by
    change ρ h (M.inc x + ρ D.ε (M.inc y)) = M.inc (M.rep h x) + ρ D.ε (M.inc (M.rep (D.c h) y))
    rw [map_add, M.inc.isIntertwining, M.inc.isIntertwining]
    change ρ h (M.inc x) + ρ h (ρ D.ε (M.inc y)) = ρ h (M.inc x) + ρ D.ε (ρ (D.c h) (M.inc y))
    rw [← Module.End.mul_apply, ← map_mul, D.commute, map_mul, Module.End.mul_apply]
  have eqv (h : L.identity.toSubgroup) (x : M.V) : E (M.rep h x) = M.rep (D.c h) (E x) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' h) x
  have conn (h : L.identity.toSubgroup) (v : L.model π) : A (ρ h v) = ρ h (A v) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (show Function.Surjective F from hp.2) v
    rw [act, a, a, act, eqv, eqv, D.involutive]
  have outer (v : L.model π) : A (ρ D.ε v) = ρ D.ε (A v) := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (show Function.Surjective F from hp.2) v
    rw [flip, a, a, flip]
  have comm (g : L.X) (v : L.model π) : A (ρ g v) = ρ g (A v) := by
    by_cases h : g ∈ L.identity
    · exact conn ⟨g,h⟩ v
    let y : L.identity.toSubgroup := ⟨D.ε * g, (Subgroup.mul_mem_iff_of_index_two hi).mpr
      (iff_of_false D.outside h)⟩
    have he : g = D.ε * y := by change g = D.ε * (D.ε * g); rw [← mul_assoc, D.square, one_mul]
    rw [he, map_mul, Module.End.mul_apply, Module.End.mul_apply, outer, conn]
  let T : ρ.IntertwiningMap ρ := ⟨A, fun g => LinearMap.ext (comm g)⟩
  obtain ⟨c,hc,_⟩ := admissibleSchur_scalarEndomorphism ρ π.property π.val.exists_eq.choose_spec.choose T
  obtain ⟨x,hx⟩ := FiniteIndexRestriction.exists_ne_zero M.rep M.irr
  have ht : A (F (x,0)) = c • F (x,0) := congrArg (fun t : ρ.IntertwiningMap ρ => t (F (x,0))) hc
  rw [a, ← map_smul] at ht
  have hz : E x = 0 := by simpa using congrArg Prod.snd ((show Function.Injective F from hp.1) ht)
  exact hx (E.injective (hz.trans (map_zero E).symm))

end LocalGroup

namespace PacketTable.Provisional.SpectralRows
variable {I U J : Type*} (R : SpectralRows I U J) {L : LocalGroup.{g}}

/-- A reflection on spectral indices with a specified full label at one
supplementary place and a connected member there for each index. -/
structure Reflected (D : L.Reflection) (π : L.Irr.{g,r}) where
  perm : Equiv.Perm J
  involutive : Function.Involutive perm
  weight : ∀ j, R.weight (perm j) = R.weight j
  localLabel : ∀ j, R.localLabel (perm j) = R.localLabel j
  aux : ∀ j, R.aux (perm j) = R.aux j
  member : J → L.ConnectedMember π
  pieces : ∀ j, Tempered.ConjugatePieces L.identity.toSubgroup D.ε (L.model π).representation
    (member j).rep (member j).inc
  transport : ∀ j, Nonempty ((member (perm j)).rep.Equiv
    ((member j).rep.comp D.c.toMulEquiv.toMonoidHom))

theorem Reflected.paired {R : SpectralRows I U J} {D : L.Reflection} {π : L.Irr.{g,r}}
    (A : R.Reflected D π) (hi : L.identity.toSubgroup.index = 2) : R.Paired := by
  refine ⟨A.perm, A.involutive, ?_, A.weight, A.localLabel, A.aux⟩
  intro j he
  have h := A.transport j
  rw [he] at h
  exact (A.member j).moved D hi (A.pieces j) h

end PacketTable.Provisional.SpectralRows
end Langlands.Endoscopy.Classification
