import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPositionTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviTransport

/-! # Simultaneously conjugating the Whittaker subgroup in an outward gallery -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Module WeylLift WeylLift.CompactLabel

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {U V : Subgroup G} {S P Q : ParabolicPair R} {k g g' : G} {χ : U →* ℂˣ}
  {r : Set (Dual ℝ S.splitPart) → G} {a : ℝˣ}

namespace Transports

variable (h : Transports U V k)

section
omit [TopologicalSpace G] [IsTopologicalGroup G]

include h in
theorem inverse_mem (v : V) : k⁻¹ * (v : G) * k ∈ U := by
  rw [← h]
  simp [mul_assoc]

/-- Read a character in the original coordinates after moving the unipotent subgroup. -/
def move (h : Transports U V k) (χ : U →* ℂˣ) : V →* ℂˣ :=
  χ.comp (((MulAut.conj k⁻¹).toMonoidHom.comp V.subtype).codRestrict U fun v => by
    change k⁻¹ * (v : G) * (k⁻¹)⁻¹ ∈ U
    rw [inv_inv]
    exact h.inverse_mem v)

theorem move_apply (v : V) : h.move χ v = χ ⟨k⁻¹ * (v : G) * k,h.inverse_mem v⟩ := by
  apply congrArg χ
  apply Subtype.ext
  change k⁻¹ * (v : G) * (k⁻¹)⁻¹ = _
  rw [inv_inv]

end

theorem move_generic (hk : k ∈ R.maximalCompact) (p : GenericPosition S χ g) :
    GenericPosition S (h.move χ) (k * g) := by
  refine ⟨p.minimal,R.maximalCompact.mul_mem hk p.compact,?_,?_,?_,?_⟩
  · intro x
    rw [← p.radical,← h (g * x * g⁻¹)]
    simp [mul_assoc]
  · have hc : Continuous (fun v : V => (⟨k⁻¹ * (v : G) * k,h.inverse_mem v⟩ : U)) :=
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    simp only [move_apply]
    exact p.continuous.comp hc
  · intro v
    rw [move_apply]
    exact p.unitary _
  · intro α hα
    obtain ⟨X,hX,u,hu,hn⟩ := p.generic α hα
    let v : V := ⟨k * (u : G) * k⁻¹,(h _).mpr u.property⟩
    refine ⟨X,hX,v,?_,?_⟩
    · change k * (u : G) * k⁻¹ = _
      rw [hu]
      group
    · have ev : (⟨k⁻¹ * (v : G) * k,h.inverse_mem v⟩ : U) = u := by
        apply Subtype.ext
        simp [v,mul_assoc]
      rwa [move_apply,ev]

theorem move_lower {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* P.zeroLeviSubgroup}
    {ψ : UnitaryAdditiveCharacter F} (c : LowerCharacter ι ψ χ g) :
    LowerCharacter ι ψ (h.move χ) (k * g) := by
  intro x v hv
  rw [move_apply]
  apply c
  change k⁻¹ * (v : G) * k = _
  rw [hv]
  group

theorem move_root {w : WeylLift P Q} (s : RootPosition R χ a w g g') :
    RootPosition R (h.move χ) a w (k * g) (k * g') := by
  cases s with
  | real p hw hc => exact .real p hw (h.move_lower hc)
  | complex p hw hc => exact .complex p hw (h.move_lower hc)

theorem move_positions (hk : k ∈ R.maximalCompact) (C : ChamberPositions S χ a r) :
    ChamberPositions S (h.move χ) a (fun d => k * r d) where
  base := h.move_generic hk C.base
  steps X Y α hb ha hw he := by
    obtain ⟨l,m,hl,hm,hs⟩ := C.steps X Y α hb ha hw he
    refine ⟨l,m,hl,hm,?_⟩
    simpa only [longAt,mul_assoc] using h.move_root hs

end Transports
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
