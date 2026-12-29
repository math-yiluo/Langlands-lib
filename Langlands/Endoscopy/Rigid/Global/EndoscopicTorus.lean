import Langlands.Endoscopy.Rigid.Global.CommonLift
import Langlands.Stabilization.StandardModel.MatrixTorusScheme
import Langlands.Endoscopy.Data.Out

/-! # The common dual torus in the endoscopic group -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CommonLift

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic Stabilization.StandardModel DualRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] {G Q : GroupScheme (Spec (CommRingCat.of F))}
  {p : G ⟶ Q} {M : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {W : Type} [Group W] [TopologicalSpace W] {π : W →* Gal(AlgebraicClosure F/F)}
  {V : Type} {Wv : V → Type} [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
  {f : ∀ i, Wv i →ₜ* W} {D : GlobalStandardEndoscopicDatum (M.weilPullback π) f}
  {m : DualModel F G M} {a : CompatibleChoices p} (l : CommonLift D m a)

/-- The endoscopic dual group viewed in the ambient matrix space. -/
abbrev endoscopicDual (D : GlobalStandardEndoscopicDatum (M.weilPullback π) f) :
    Subgroup (ComplexGL M.n) := D.datum.dual

/-- The global maximal dual torus containing the original element. -/
def endoscopicTorus : TorusDualPoints a.source →* ComplexGL M.n :=
  conjEmbed l.g⁻¹ (m.embed a.source)

theorem endoscopicTorus_apply (t) :
    l.endoscopicTorus t = l.g⁻¹ * m.embed a.source t * l.g := by
  rw [endoscopicTorus, conjEmbed_apply, inv_inv]

theorem endoscopicTorus_s : l.endoscopicTorus l.s = D.datum.s := by
  rw [endoscopicTorus_apply, l.image, ← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right]
  rfl

theorem endoscopicTorus_centralizer :
    M.dual ⊓ Subgroup.centralizer (l.endoscopicTorus.range : Set (ComplexGL M.n)) =
      l.endoscopicTorus.range := by
  apply conjEmbed_centralizer _ _ _ (m.isDual a.source).2.2.2.1
  intro x
  rw [inv_inv]
  refine ⟨fun hx => M.dual.mul_mem (M.dual.mul_mem (M.dual.inv_mem l.mem) hx) l.mem, fun hx => ?_⟩
  simpa only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
    M.dual.mul_mem (M.dual.mul_mem l.mem hx) (M.dual.inv_mem l.mem)

theorem endoscopicTorus_diag :
    ∃ (P : ComplexGL M.n) (w : Fin M.n → a.source.lattice (AlgebraicClosure F)),
      ∀ t, (P * l.endoscopicTorus t * P⁻¹).val =
        Matrix.diagonal (fun i => (t (ofAdd (w i)) : ℂ)) := by
  obtain ⟨P, w, he⟩ := (m.isDual a.source).2.2.1
  exact ⟨_, _, conjEmbed_diag l.g⁻¹ _ P w he⟩

theorem endoscopicTorus_le : l.endoscopicTorus.range ≤ endoscopicDual D := by
  obtain ⟨P, w, hw⟩ := l.endoscopicTorus_diag
  obtain ⟨hfree, hfin⟩ := Langlands.Endoscopy.Global.Realization.choice_lattice_free_finite a.source
  have hconn := MatrixClosure.isConnected_of_isMatrixTorus
    (isMatrixTorus_range (Module.finBasis ℤ _) _ P w hw)
  let s : ComplexGL M.n := D.datum.s
  have he : (endoscopicDual D : Set (ComplexGL M.n)) =
      connectedComponentIn {g | g ∈ M.dual ∧ s * g = g * s} 1 := by
    rw [← dual_weilPullback M π]
    exact D.datum.dual_eq
  change (l.endoscopicTorus.range : Set (ComplexGL M.n)) ⊆ (endoscopicDual D : Set _)
  rw [he]
  apply hconn.isPreconnected.subset_connectedComponentIn l.endoscopicTorus.range.one_mem
  intro x hx
  have h := l.endoscopicTorus_centralizer.ge hx
  exact ⟨h.1, Subgroup.mem_centralizer_iff.mp h.2 s ⟨l.s, l.endoscopicTorus_s⟩⟩

theorem endoscopicTorus_selfCentralizing :
    endoscopicDual D ⊓ Subgroup.centralizer (l.endoscopicTorus.range : Set (ComplexGL M.n)) =
      l.endoscopicTorus.range := by
  have hd : endoscopicDual D ≤ M.dual := by
    rw [← dual_weilPullback M π]
    exact D.datum.dual_le
  apply le_antisymm
  · exact (inf_le_inf_right _ hd).trans l.endoscopicTorus_centralizer.le
  · exact le_inf l.endoscopicTorus_le (l.endoscopicTorus_centralizer.ge.trans inf_le_right)

section Realization

variable {k : Type} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
  (b : Choice k H)

/-- Compare any diagonalized endoscopic maximal torus with the common
torus, using conjugation *inside* the dual endoscopic group. -/
theorem exists_comparison
    (halg : Algebraic (endoscopicDual D))
    (hconn : IsConnected (endoscopicDual D : Set (ComplexGL M.n)))
    (j : TorusDualPoints b →* ComplexGL M.n) (hj : Function.Injective j)
    (hdiag : ∃ (P : ComplexGL M.n) (w : Fin M.n → b.lattice (AlgebraicClosure k)),
      ∀ t, (P * j t * P⁻¹).val = Matrix.diagonal (fun i => (t (ofAdd (w i)) : ℂ)))
    (hcent : endoscopicDual D ⊓ Subgroup.centralizer (j.range : Set (ComplexGL M.n)) = j.range) :
    ∃ x : ComplexGL M.n, x ∈ endoscopicDual D ∧
      ∃ e : b.lattice (AlgebraicClosure k) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F),
        ∀ t, j (t.comp e.toLinearMap.toAddMonoidHom.toMultiplicative) =
          x * l.endoscopicTorus t * x⁻¹ := by
  obtain ⟨P, w, hw⟩ := hdiag
  obtain ⟨P', w', hw'⟩ := l.endoscopicTorus_diag
  obtain ⟨hb, hb'⟩ := Langlands.Endoscopy.Global.Realization.choice_lattice_free_finite b
  obtain ⟨ha, ha'⟩ := Langlands.Endoscopy.Global.Realization.choice_lattice_free_finite a.source
  obtain ⟨y, hy, e, he⟩ := exists_latticeEquiv_of_conj_groups matrixMaximalTorusConjugacy
    halg hconn 1 (G := endoscopicDual D) (fun _ => by rw [one_mul, inv_one, mul_one])
    (Module.finBasis ℤ _) (Module.finBasis ℤ _) j l.endoscopicTorus hj
    (conjEmbed_injective _ (m.isDual a.source).1) P P' w w' hw hw' hcent
    l.endoscopicTorus_selfCentralizing
  refine ⟨y⁻¹, (endoscopicDual D).inv_mem hy, e.toIntLinearEquiv, fun t => ?_⟩
  rw [← he t]
  simp only [one_mul, inv_one, mul_one, inv_inv, ← mul_assoc, inv_mul_cancel,
    inv_mul_cancel_right]
  rfl

/-- The diagonalization and centralizer hypotheses come from the dual
model of an ordinary endoscopic realization. -/
theorem exists_comparison_model
    {N : Subgroup (ComplexGL M.n × Gal(AlgebraicClosure k/k))}
    {hN : IsConnected ((fun z : ComplexGL M.n => (z, (1 : Gal(AlgebraicClosure k/k)))) ⁻¹'
      (N : Set (ComplexGL M.n × Gal(AlgebraicClosure k/k))))}
    (mH : DualModel k H ⟨M.n, N, hN⟩)
    (hd : (⟨M.n, N, hN⟩ : MatrixLGroup _).dual = endoscopicDual D) :
    ∃ x : ComplexGL M.n, x ∈ endoscopicDual D ∧
      ∃ e : b.lattice (AlgebraicClosure k) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F),
        ∀ t, mH.embed b (t.comp e.toLinearMap.toAddMonoidHom.toMultiplicative) =
          x * l.endoscopicTorus t * x⁻¹ := by
  obtain ⟨hinj, _, hdiag, hcent, _⟩ := mH.isDual b
  apply l.exists_comparison b _ _ _ hinj hdiag
  · rw [← hd]
    exact hcent
  · rw [← hd]
    exact mH.algebraic
  · rw [← hd]
    exact hN

end Realization

section Global

variable [NumberField F] {S : Langlands.Endoscopy.Global.Setting F} {d : S.Datum}
  {A : GroupScheme (Spec (CommRingCat.of F))} {q : S.twist.star.G ⟶ A}
  {t : CompatibleChoices q}

theorem exists_global_comparison (s : CommonLift d S.dualModel t)
    (R : Langlands.Endoscopy.Global.Realization d) (b : Choice F R.group.G) :
    ∃ x : ComplexGL S.galoisL.n, x ∈ endoscopicDual d ∧
      ∃ e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ] t.source.lattice (AlgebraicClosure F),
        ∀ z, R.dualModel.embed b (z.comp e.toLinearMap.toAddMonoidHom.toMultiplicative) =
          x * s.endoscopicTorus z * x⁻¹ :=
  s.exists_comparison_model b R.dualModel R.dual_eq

open Langlands.Global Stabilization.Geometric in
theorem exists_local_comparison (s : CommonLift d S.dualModel t)
    (R : Langlands.Endoscopy.Global.Realization d) (v : Langlands.Global.Place F)
    (b : Choice (AtPlace F v) (R.localGroup v)) :
    ∃ x : ComplexGL S.galoisL.n, x ∈ (d.localizeStandard v).dual ∧
      ∃ e : b.lattice (AlgebraicClosure (AtPlace F v)) ≃ₗ[ℤ] t.source.lattice (AlgebraicClosure F),
        ∀ z, (R.localDualModel v).embed b (z.comp e.toLinearMap.toAddMonoidHom.toMultiplicative) =
          x * s.endoscopicTorus z * x⁻¹ := by
  obtain ⟨x, hx, e, he⟩ := s.exists_comparison_model b (R.localDualModel v)
    ((dual_weilPullback R.galoisL (S.G.localization v).closure.res.toMonoidHom).trans R.dual_eq)
  refine ⟨x, ?_, e, he⟩
  change x ∈ (d.localize v).dual
  rw [d.localize_dual v]
  exact hx

end Global

end Langlands.Endoscopy.Rigid.Global.CommonLift
