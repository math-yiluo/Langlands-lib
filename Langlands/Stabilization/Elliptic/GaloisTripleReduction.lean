import Langlands.Stabilization.Elliptic.GaloisTripleComparison
import Langlands.Stabilization.Elliptic.QuasiSplitRealization
import Langlands.Stabilization.Elliptic.OuterActionLift
import Langlands.Stabilization.Elliptic.UnitaryNonsplit
import Langlands.Stabilization.Coefficient.SemisimpleCentralizer

/-! # Existence of elliptic triples and the elliptic comparison from its structural inputs -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data
open scoped Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F]

/-! ## Structure of the dual group of an extension datum -/

namespace ExtensionDatum

variable {G : GroupScheme (Spec (CommRingCat.of F))} {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The dual group of an extension datum in the L-group of a dual model is Zariski closed,
connected, and has no nontrivial normal unipotent subgroup. -/
theorem dual_structure (hS2 : Coefficient.SemisimpleCentralizerStatement)
    (M0 : DualModel F G L) (D : ExtensionDatum L) :
    StandardModel.Algebraic D.dual ∧ IsConnected (D.dual : Set (ComplexGL L.n)) ∧
      ∀ N : Subgroup D.dual, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥ := by
  have hdual : (D.dual : Set (ComplexGL L.n)) =
      connectedComponentIn {g | g ∈ L.dual ∧ D.s * g = g * D.s} 1 := D.dual_eq
  have halgL : StandardModel.Algebraic L.dual := M0.algebraic
  have hLconn : IsConnected (L.dual : Set (ComplexGL L.n)) := L.connected
  have h := hS2 L.dual halgL hLconn M0.reductive D.s D.s_mem D.semisimple D.dual hdual
  have hconn : IsConnected (D.dual : Set (ComplexGL L.n)) := by
    rw [hdual]
    exact isConnected_connectedComponentIn_iff.mpr ⟨L.dual.one_mem, by simp⟩
  exact ⟨h.1, hconn, h.2⟩

/-- The group of an extension datum is closed in `GL_n(ℂ) × Γ`. -/
theorem isClosed_group (M0 : DualModel F G L) (D : ExtensionDatum L) :
    IsClosed (D.group : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) := by
  have h := D.isClosed.trans M0.closed
  convert h using 1
  ext p
  constructor
  · intro hp
    exact ⟨⟨p, D.le hp⟩, hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact hq

/-- The dual group of an extension datum is closed in `GL_n(ℂ)`. -/
theorem isClosed_dual (M0 : DualModel F G L) (D : ExtensionDatum L) :
    IsClosed (D.dual : Set (ComplexGL L.n)) := by
  have h := (D.isClosed_group M0).preimage
    (continuous_id.prodMk (continuous_const (y := (1 : Gal(AlgebraicClosure F/F)))))
  exact h

end ExtensionDatum

variable [NumberField F]

/-! ## Existence of a triple over each datum -/

/-- Every elliptic datum in the L-group of a dual model underlies a triple. -/
theorem GaloisEllipticDatum.exists_triple (hS2 : Coefficient.SemisimpleCentralizerStatement)
    (hP : OuterActionLiftStatement) (hI1 : QuasiSplitRealizationStatement)
    {G : GroupScheme (Spec (CommRingCat.of F))} {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
    (M0 : DualModel F G L) (D : GaloisEllipticDatum F L) :
    ∃ A : GaloisEllipticTriple F L, A.toGaloisEllipticDatum = D := by
  obtain ⟨halg, hconn, hred⟩ := D.D.dual_structure hS2 M0
  have hopen : ∃ U : Subgroup Gal(AlgebraicClosure F/F),
      IsOpen (U : Set Gal(AlgebraicClosure F/F)) ∧
      ∀ x ∈ D.D.group, x.2 ∈ U → ∃ h ∈ D.D.dual, ∀ y ∈ D.D.dual,
        x.1 * y * x.1⁻¹ = h * y * h⁻¹ := by
    obtain ⟨U, hU, hUin⟩ := D.D.outer_open
    exact ⟨U, hU, fun x hx hxU => hUin x hx hxU⟩
  obtain ⟨c, hc, hnorm, hlift⟩ := hP D.D.dual D.D.group halg hconn hred
    (fun g => (D.D.mem_dual_iff g).symm) D.D.onto hopen
  let Γc := UnitaryNonsplit.twisted D.D.dual c hnorm
  have hset : (fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (Γc : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) =
      (D.D.dual : Set (ComplexGL L.n)) :=
    Set.ext fun g => UnitaryNonsplit.mem_twisted_one (hq := hnorm) g
  have hconn𝒢 : IsConnected ((fun g => (g, (1 : Gal(AlgebraicClosure F/F)))) ⁻¹'
      (Γc : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F)))) := by
    rw [hset]
    exact hconn
  have hdual : (⟨L.n, Γc, hconn𝒢⟩ :
      MatrixLGroup Gal(AlgebraicClosure F/F)).dual = D.D.dual :=
    Subgroup.ext fun g => UnitaryNonsplit.mem_twisted_one (hq := hnorm) g
  have hclosed : IsClosed
      (Γc : Set (ComplexGL L.n × Gal(AlgebraicClosure F/F))) := by
    have hcont : Continuous
        (fun p : ComplexGL L.n × Gal(AlgebraicClosure F/F) => p.1 * (c p.2)⁻¹) :=
      continuous_fst.mul (hc.comp continuous_snd).inv
    exact (D.D.isClosed_dual M0).preimage hcont
  have hsec : ∃ s : Gal(AlgebraicClosure F/F) →* ComplexGL L.n,
      Continuous s ∧ ∀ σ, (s σ, σ) ∈ Γc :=
    ⟨c, hc, UnitaryNonsplit.lift_mem_twisted (hq := hnorm)⟩
  have halg𝒢 : (⟨L.n, Γc, hconn𝒢⟩ :
      MatrixLGroup Gal(AlgebraicClosure F/F)).Algebraic := by
    unfold MatrixLGroup.Algebraic
    rw [hdual]
    exact halg
  have hred𝒢 : ∀ N : Subgroup (⟨L.n, Γc, hconn𝒢⟩ :
      MatrixLGroup Gal(AlgebraicClosure F/F)).dual, N.Normal →
      (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥ := by
    rw [hdual]
    exact hred
  obtain ⟨H, hH, ⟨M⟩⟩ := hI1 F ⟨L.n, Γc, hconn𝒢⟩ hclosed hsec halg𝒢
    hred𝒢
  refine ⟨{
      toGaloisEllipticDatum := D
      H := H
      quasiSplit := hH
      galoisGroup := Γc
      connected := hconn𝒢
      dual_eq := hdual
      outer := fun x hx => ?_
      model := M }, rfl⟩
  obtain ⟨h, hh, hxh⟩ := hlift x hx
  exact ⟨c x.2, UnitaryNonsplit.lift_mem_twisted (hq := hnorm) x.2, h, hh, hxh⟩

/-! ## The comparison -/

/-- Kottwitz's elliptic comparison (1984, §§7.1–7.6) for extension data follows from the
finiteness of outer automorphisms of untwisted data, the structure of semisimple centralizers,
continuous lifts of outer actions, the realization of matrix L-groups by quasi-split groups, and
the realization and inner classes of dual isomorphisms. -/
theorem galoisEllipticTriple_of_structure (hOut : UntwistedOutFiniteStatement)
    (hS2 : Coefficient.SemisimpleCentralizerStatement) (hP : OuterActionLiftStatement)
    (hI1 : QuasiSplitRealizationStatement) (hI2 : DualIsomorphismRealizationStatement)
    (hI3 : InnerRealizationDualStatement) : GaloisEllipticTripleStatement := by
  intro F _ _ G L _ hM0
  obtain ⟨M0⟩ := hM0
  obtain ⟨hfin, hcmp⟩ := galoisEllipticTriple_comparison hOut hI2 hI3 M0
  exact ⟨fun D => ⟨hfin D, GaloisEllipticDatum.exists_triple hS2 hP hI1 M0 D⟩, hcmp⟩

end Langlands.Stabilization.Elliptic
