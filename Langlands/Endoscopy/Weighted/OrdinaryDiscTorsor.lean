import Langlands.Endoscopy.Weighted.LocalModelTorsor
import Langlands.Ngo.Endoscopy.Data
import Langlands.Ngo.Endoscopy.InductionProof

/-! # A common unramified reduction for the two outer torsors -/

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Langlands Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.Weighted Langlands.Ngo Langlands.Ngo.EtaleRightTorsor
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 8000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type} [Group Γ] [Finite Γ]
  {Δ Δ' : Type} [Group Δ] [Group Δ']

local notation "K" => SeparableClosure F
set_option quotPrecheck false in
local notation "O" => ↥𝒪[F]
local notation "X" => Spec (CommRingCat.of O)
local notation "η" => Over.mk (algebraBaseMap F K ≫ Spec.algebraMap O F)

namespace Langlands.Endoscopy.Weighted.LocalModel

/-- A chosen geometric generic frame with prescribed action, together with
a frame over an extension of the residue field. -/
structure DiscFrame (π : UnramifiedQuotient F Γ) (ρ : Γ →* Δ)
    (P : EtaleRightTorsor X Δ) where
  q : P.F.obj (op η)
  galois : ∀ σ : K ≃ₐ[F] K, P.F.map (galoisOver σ).op q =
    P.act q (LocallyConstant.const _ (ρ (π.proj σ)))
  k : Type
  [field : Field k]
  [algebra : Algebra 𝓀[F] k]
  special : P.F.obj (op (Over.mk (algebraBaseMap 𝓀[F] k ≫ Spec.algebraMap O 𝓀[F])))

attribute [instance] DiscFrame.field DiscFrame.algebra

namespace DiscFrame
variable {π : UnramifiedQuotient F Γ} {ρ : Γ →* Δ}
  {P : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Δ}
  {Q : EtaleRightTorsor (Spec (CommRingCat.of ↥𝒪[F])) Δ'} {f : Δ →* Δ'}

theorem exists_frame (π : UnramifiedQuotient F Γ) (ρ : Γ →* Δ) :
    ∃ P : EtaleRightTorsor X Δ, Nonempty (DiscFrame π ρ P) := by
  obtain ⟨P, q, hq, k, _, _, ⟨s⟩⟩ := exists_unramifiedTorsor π ρ
  exact ⟨P, ⟨⟨q, hq, k, s⟩⟩⟩

theorem change_galois (A : DiscFrame π ρ P) (a : ChangeOfGroup P Q f)
    (σ : K ≃ₐ[F] K) :
    Q.F.map (galoisOver σ).op (a.map.app (op η) A.q) =
      Q.act (a.map.app (op η) A.q) (LocallyConstant.const _ (f (ρ (π.proj σ)))) := by
  rw [← NatTrans.naturality_apply, A.galois, a.map_act]
  rfl

/-- Transport both frames by a change of structure group, keeping the same
extension for the special fibre. -/
def change (A : DiscFrame π ρ P) (a : ChangeOfGroup P Q f)
    {ρ' : Γ →* Δ'} (h : f.comp ρ = ρ') : DiscFrame π ρ' Q where
  q := a.map.app (op η) A.q
  galois σ := by
    rw [← h]
    exact A.change_galois a σ
  k := A.k
  field := A.field
  algebra := A.algebra
  special := a.map.app (op (Over.mk (algebraBaseMap 𝓀[F] A.k ≫ Spec.algebraMap O 𝓀[F]))) A.special

end DiscFrame
end Langlands.Endoscopy.Weighted.LocalModel

namespace Langlands.Ngo.PointedDatum
open Langlands.Endoscopy.Weighted.LocalModel

variable [TopologicalSpace Γ] {D : BasedDatum.{0,0,0}}
  {ρG : Γ →* basedAutomorphisms D.datum D.base} (d : PointedDatum D ρG)
  (π : UnramifiedQuotient F Γ)

/-- The common reduction torsor realizes the pointed action itself. -/
structure DiscReduction where
  P : EtaleRightTorsor X (KappaPi0 D d.κ d.b)
  frame : DiscFrame π d.ρκ P

namespace DiscReduction

theorem nonempty : Nonempty (DiscReduction d π) := by
  obtain ⟨P, ⟨A⟩⟩ := DiscFrame.exists_frame π d.ρκ
  exact ⟨P, A⟩

variable {d π} (B : DiscReduction d π)

/-- The outer torsor for the ambient datum. -/
def outer := Induction.induced B.P (kappaOG D d.κ d.b)

/-- Endoscopic datum on the disc with the original dual torus point and base. -/
def datum : TorsorDatum D B.outer :=
  ⟨d.κ, d.b, d.positive, B.P, Induction.unit B.P (kappaOG D d.κ d.b)⟩

/-- The outer torsor for the endoscopic group, with the common frame map. -/
def associated : B.datum.Associated where
  Q := Induction.induced B.P (kappaOH D d.κ d.b)
  overH := Induction.unit B.P (kappaOH D d.κ d.b)

def ambient : DiscFrame π ρG B.outer :=
  B.frame.change B.datum.overG d.overG

def endoscopic : DiscFrame π d.ρH B.associated.Q :=
  B.frame.change B.associated.overH rfl

theorem ambient_frame : B.ambient.q = B.datum.overG.map.app (op η) B.frame.q := rfl

theorem endoscopic_frame :
    B.endoscopic.q = B.associated.overH.map.app (op η) B.frame.q := rfl

end DiscReduction
end Langlands.Ngo.PointedDatum
