import Langlands.Endoscopy.Classification.LocalSystem
import Mathlib.LinearAlgebra.Trace

/-! # Co-temperedness on both sides of an endoscopic split -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Packet

universe u v w i g r o a

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- A block twist across two group indices is implemented by a change of basis
and a character of the Weil group. Only existence of the character is needed here. -/
def WeilTwists : Prop :=
  ∀ (G H : Index (Quadratic W)) (p : G.extension = K) (q : H.extension = K)
    (η : B.C.U →* ℂˣ), B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
    ∀ b, ∃ (e : G.Weil ≃* H.Weil) (χ : G.Weil →* ℂˣ)
      (A : (Fin (B.C.dim b) → ℂ) ≃ₗ[ℂ] (Fin (B.C.dim (B.C.twist η b)) → ℂ)),
      ∀ w d a, Matrix.toLin' ((B.block H q (B.C.twist η b)).val ((e w, d), a)).val =
        (χ w : ℂ) • A.conj (Matrix.toLin' ((B.block G p b).val ((w, d), a)).val)

/-- The restricted trace comparison needed for the co-tempered factors. -/
def DeligneTwist : Prop :=
  ∀ (G H : Index (Quadratic W)) (p : G.extension = K) (q : H.extension = K)
    (η : B.C.U →* ℂˣ), B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
    ∀ b d, Matrix.trace ((B.block H q (B.C.twist η b)).val ((1, d), 1)).val =
      Matrix.trace ((B.block G p b).val ((1, d), 1)).val

/-- Both halves of the paired part and each good occurrence are tested. -/
def TrivialDeligneBlocks (x : Key K) : Prop :=
  ∀ b ∈ (B.P x).blocks, ∀ d : SL₂, (B.block x.G x.field_eq b).val ((1, d), 1) = 1

end PacketTable

/-- The standard degrees add for every representative. A nonzero class forces
strict descent. Co-temperedness passes to both chosen twisted parameters. -/
def LocalFactorsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K),
    (B.WeilTwists → B.DeligneTwist) ∧
    (∀ x, B.Presents x → (x.G.CoTempered x.ψ ↔ B.TrivialDeligneBlocks x)) ∧
    ∀ (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B) (x : Key K) (s : A (B.P x).I),
      let y := (D.choice x s).pos.key
      let z := (D.choice x s).neg.key
      y.G.degree + z.G.degree = x.G.degree ∧
      ((B.P x).family.centralRelations.mkQ s ≠ 0 →
        y.G.degree < x.G.degree ∧ z.G.degree < x.G.degree) ∧
      ((∀ k, B.Presents k) → B.DeligneTwist → x.G.CoTempered x.ψ →
        y.G.CoTempered y.ψ ∧ z.G.CoTempered z.ψ)

end Langlands.Endoscopy.Classification
