import Langlands.Endoscopy.GlobalPacket.Exhaustion.LevelCorrections
import Langlands.Stabilization.Global.HeckeLevelsProof

/-! # Simultaneous choice of levels for proper corrections -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 6500000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r u v w k

theorem levelCorrections : LevelCorrectionsStatement.{r,u,v,w,k} := by
  intro F _ _ Idx A D X _ _ K ram I T S B P N d U E _ _ _ C n Φ O Y Z R Q A₀ hY J V
  let s := P.system.support J.datum J.ell J.σ V
  let f := P.system.representatives J.datum J.ell J.σ V
  let ht := fun ψ => Y.traceable Q U.ordinary (Φ.t ψ) (Φ.c ψ)
  have he : ∀ᶠ L : Finset (FinitePlace F) in atTop, ∀ e ∈ s, ∀ ψ z,
      LevelCorrections.Row U Y Q V L ψ e z ↔ z = J.correction ψ (ht ψ) e (f e) := by
    rw [eventually_all_finset s]
    intro e _
    by_cases h : e ∈ Z.simple
    · let j : Z.simple := ⟨e, h⟩
      let _ := Z.affine j.val
      let _ := Z.finiteType j.val
      let G := J.stage j
      obtain ⟨b, hb⟩ := (f e).property.2.2.2
      obtain ⟨L₀, hL₀, hL⟩ := (heckeLevels G.X.D G.X.U.K G.X.levels).2.1 b G.X.V
      filter_upwards [eventually_ge_atTop L₀] with L hle
      intro ψ z
      let H := Z.properSystem Φ R U.ordinary j (Φ.t ψ) (Φ.t_nonneg ψ)
        (Q.products j _ (Φ.t_nonneg ψ)) Y.expansions
      have hpar := ((hY.simple Z R Q).2.1 ψ).1 j
      have eq := hpar.2.2.2.2
      simp only [LevelCorrections.Row, dite_eq_left h]
      constructor
      · rintro ⟨hl, l, hlf, g, hg, hz⟩
        have heq := ((eq L hl l).2 g hg).2
        exact (hz.trans heq.symm).trans (congrArg (J.correction ψ (ht ψ) e) hlf)
      · rintro rfl
        let l : G.X.Level L := ⟨(f e).val, (hL L hle).2 _ (f e).property hb⟩
        have hl : G.X.V ⊆ L := hL₀.trans hle
        have hsym : (includeLevel l).val ∈ G.X.D.symmetric G.σ := (V.val e).property
        choose y _ hy' using H.symmetric (includeLevel l) hsym
        have hy : H.B.Matching L l y := fun i _ => hy' i
        exact ⟨hl, l, rfl, y, hy, ((eq L hl l).2 y hy).2⟩
    · apply Eventually.of_forall
      intro L ψ z
      rw [J.correction_product ψ (ht ψ) e h]
      simp only [LevelCorrections.Row, dite_eq_right h]
      rfl
  filter_upwards [he] with L hL
  intro ψ z
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact Finset.sum_congr rfl fun e h => congrArg (P.system.iota e * ·) ((hL e h ψ _).mp (hb e h))
  · rintro rfl
    exact ⟨fun e => J.correction ψ (ht ψ) e (f e), fun e h => (hL e h ψ _).mpr rfl, rfl⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
