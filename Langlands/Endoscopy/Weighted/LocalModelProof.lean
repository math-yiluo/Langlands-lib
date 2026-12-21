import Langlands.Endoscopy.Weighted.LocalModelAssembly
import Langlands.Endoscopy.Weighted.LocalModelFromAmbient
import Langlands.Endoscopy.Weighted.LocalModelTorsor
import Langlands.Endoscopy.Weighted.LocalModelFrame

/-! # The local model of an unramified Levi subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Nonstandard Langlands.GroupScheme.SplitExistence.ChevalleyData Langlands.LinearAlgebra
open scoped CategoryTheory.MonObj ValuativeRel

universe u

set_option maxHeartbeats 1600000

/-- Over a nonarchimedean local field of characteristic `p`, with `p` dividing neither the order
of the Weyl group nor the order of `Γ`, an unramified action `σ` and a Levi subset `M` with Levi
directions are realized by quasi-split groups with an integral model, a rational Levi subgroup and
compatible integral pinnings. -/
theorem localModelStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    (π : UnramifiedQuotient F Γ) (σ : Γ →* D.datum.Aut) (M : Set D.I)
    (p : ℕ) [Fact p.Prime] [CharP F p] : LocalModelStatement π σ M p := by
  intro hw _ _ hd
  obtain ⟨_, l, _, hinv, _, hl, _⟩ := exists_regular_direction hd
  obtain ⟨B, -, hB⟩ := exists_invariant_base l hl hinv
  obtain ⟨P, q, hq, k', _, _, ⟨e⟩⟩ := exists_unramifiedTorsor π (copyAction σ B hB)
  obtain ⟨Bt, H, j, hBt, hH, hj⟩ := exists_twistData (copy.{u} D B) (primeFieldBase F p) P
  have := hBt
  have := hH.isAffineHom
  have := (hH.isConnectedReductive_algebraMap F).isAffineHom
  obtain ⟨hsplit, hmaxSplit, hroot⟩ :=
    frame_generic π (copyAction σ B hB) (primeFieldBase F p) Bt H j hj q hq
  have hmax := frame_special (primeFieldBase F p) Bt H j hj k' e
  obtain ⟨A⟩ := exists_ambient_of_frames π σ B hB (primeFieldBase F p) Bt H j hH hj
    hmax hsplit hmaxSplit hroot
  exact of_ambientData hw hd A

end Langlands.Endoscopy.Weighted.LocalModel
