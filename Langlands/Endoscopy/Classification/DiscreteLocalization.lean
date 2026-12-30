import Langlands.Endoscopy.Classification.LateArthurShift
import Langlands.Endoscopy.Classification.SupplementaryComparison
import Langlands.Endoscopy.Classification.ReflectedRows
import Langlands.Endoscopy.GlobalPacket.EvenOrbit
import Langlands.Endoscopy.ECR.CoTempered

/-! # Full localization and the orbit coefficient for a matched place -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Langlands.Global GlobalPacket Packet Parameter.GlobalGL Parameter.LocalKind Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u v w i g r o e g' r'

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c}

namespace PlaceMatch
variable {f : Components (fixedData c) nonarchimedean x.G.Weil} (M : B.PlaceMatch x s f)

/-- Lift a local representative one coordinate at a time using the matched blocks. -/
theorem full_onto : Function.Surjective M.localization.full := by
  intro y
  obtain ⟨a,rfl⟩ := M.localization.family.centralRelations.mkQ_surjective y
  refine ⟨s.family.centralRelations.mkQ (fun j => a (M.parent.symm j)), ?_⟩
  rw [Localization.full_mk]
  apply congrArg M.localization.family.centralRelations.mkQ
  funext j
  change a (M.parent.symm (M.parent j)) = a j
  rw [Equiv.symm_apply_apply]

theorem full_arthur : M.localization.full (s.family.centralRelations.mkQ (Late.arthurVector s)) =
    (B.P x).family.centralRelations.mkQ (B.P x).sArthur := by
  rw [Localization.full_mk, ECR.Parameter.sArthur_eq]
  apply congrArg (B.P x).family.centralRelations.mkQ
  funext j
  change Late.arthurVector s (M.parent j) = _
  simp only [Late.arthurVector, arthurElement, M.arthur]

/-- Prescribe the supplementary character on the whole global quotient, with
both the root number and the requested local Fourier label included. -/
def discreteLocalization {R : PairFactors s} (signs : R.Signs)
    (χ : AddChar (B.P x).family.Full ℂ) : AuxiliaryLocalization χ s.family.Full where
  loc := M.localization.full.toAddMonoidHom
  onto := M.full_onto
  shift := s.family.centralRelations.mkQ (Late.arthurVector s)
  epsilon := signs.epsilon
  supplement := signs.epsilon⁻¹ * (χ.compAddMonoidHom M.localization.full.toAddMonoidHom)⁻¹
  prescribe y := by
    rw [AddChar.mul_apply, AddChar.inv_apply, AddChar.inv_apply]
    exact congrArg (fun t => signs.epsilon (-y) * χ t) (map_neg M.localization.full y)

end PlaceMatch

namespace Provisional.SpectralRows
variable {I U J : Type*} (R : SpectralRows I U J)

/-- Only the all-even case for an even orthogonal group requires an index-two
reflection at a supplementary place. -/
theorem orbit_admissible
    (classicalGroup : x.G.kind ≠ .unitary → c = RingEquiv.refl E)
    (deg : Parameter.GlobalGL.degree s.sum = x.G.degree)
    (flip : x.G.kind = .evenO → (∀ j : s.Index, Even j.val.degree) →
      ∃ (L : LocalGroup.{g'}) (D : L.Reflection) (π : L.Irr.{g',r'}),
        L.identity.toSubgroup.index = 2 ∧ Nonempty (R.Reflected D π)) :
    R.Admissible (Late.orbitCount s x.G.kind) := by
  by_cases h : x.G.kind = .evenO
  · have hc := classicalGroup (by simp [h])
    subst c
    have he : Even (Parameter.GlobalGL.degree s.sum) := by
      rw [deg]
      generalize x.G = G at h ⊢
      cases G <;> simp [Index.kind, Index.degree] at h ⊢
    rw [h, Late.orbitCount, evenOrbit s he]
    split
    · next ha =>
        obtain ⟨_, _, _, hi, ⟨T⟩⟩ := flip h ha
        exact Or.inr ⟨rfl,T.paired hi⟩
    · exact Or.inl rfl
  · left
    cases hk : x.G.kind <;> simp_all only [Late.orbitCount, ne_eq, not_true_eq_false]

end Provisional.SpectralRows
end Langlands.Endoscopy.Classification.PacketTable
