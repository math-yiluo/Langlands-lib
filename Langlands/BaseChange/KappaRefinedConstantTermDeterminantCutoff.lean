import Langlands.BaseChange.KappaConstantTermStages
import Langlands.Group.GL.BlockDeterminant
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Block determinant cutoffs of refined weighted constant terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]

/-- In the refined constant term, a cutoff on the coarse block determinants is evaluated
on the inner Levi point embedded in those blocks. -/
def KappaRefinedConstantTermDeterminantCutoffStatement : Prop :=
  ∀ (κ : Fˣ →* Circle) (D : Set (Fin B.length → Fˣ))
    (hD : IsClopen ((fun x : B.Levi F => fun i => determinant (x i)) ⁻¹' D))
    (g : SchwartzBruhat (B.Levi F)) (m : ∀ i, (S i).Levi F),
    kappaRefinedConstantTerm F B S κ (SchwartzBruhat.cutoff hD g) m =
      D.indicator (fun _ => kappaRefinedConstantTerm F B S κ g m)
        (fun i => determinant ((S i).leviEmbedding F (m i)))

theorem kappaRefinedConstantTermDeterminantCutoff :
    KappaRefinedConstantTermDeterminantCutoffStatement (F := F) B S := by
  intro κ D hD g m
  let d : Fin B.length → Fˣ := fun i => determinant ((S i).leviEmbedding F (m i))
  have hdet (i : Fin B.length) (v : (S i).unipotentSubgroup F) :
      determinant v.val = 1 := by
    rcases v with ⟨_, p, hp, rfl⟩
    have hproj : (S i).leviProjection F p = 1 := hp
    change determinant p.val = 1
    rw [determinant_blockParabolic (S i) p, hproj]
    simp
  have hmem (a : B.Levi F) (v : ∀ i, (S i).unipotentSubgroup F) :
      a⁻¹ * (fun i => (S i).leviEmbedding F (m i) * (v i).val) * a ∈
        (fun x : B.Levi F => fun i => determinant (x i)) ⁻¹' D ↔ d ∈ D := by
    have he : (fun i => determinant
        ((a i)⁻¹ * ((S i).leviEmbedding F (m i) * (v i).val) * a i)) = d := by
      funext i
      dsimp only [d]
      rw [map_mul, map_mul, map_inv, map_mul, hdet, mul_one,
        mul_right_comm, inv_mul_cancel, one_mul]
    exact Set.mem_preimage.trans (he ▸ Iff.rfl)
  change _ = D.indicator (fun _ => kappaRefinedConstantTerm F B S κ g m) d
  by_cases hd : d ∈ D
  · have hy (a) (v) := (hmem a v).mpr hd
    simp only [kappaRefinedConstantTerm, SchwartzBruhat.cutoff_apply,
      Set.indicator_of_mem hd, Set.indicator_of_mem (hy _ _)]
  · have hy (a) (v) := fun h => hd ((hmem a v).mp h)
    simp only [kappaRefinedConstantTerm, SchwartzBruhat.cutoff_apply,
      Set.indicator_of_notMem hd, Set.indicator_of_notMem (hy _ _), mul_zero, integral_zero]

end Langlands.BaseChange
