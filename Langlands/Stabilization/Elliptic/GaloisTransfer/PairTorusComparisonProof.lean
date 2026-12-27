import Langlands.Stabilization.Elliptic.GaloisTransfer.PairTorusComparison
import Langlands.Stabilization.Elliptic.DualRealization.MatrixTorus
import Langlands.Stabilization.Elliptic.DualRealization.Pinning
import Langlands.Stabilization.Elliptic.DualRealization.WeylTransport
import Langlands.Stabilization.Elliptic.RegularTransferUnique
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof

/-! # Comparing the dual tori in the endoscopic group -/

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Endoscopy.Generic Endoscopy.Parameter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
local notation "K" => AlgebraicClosure F

/-- The two dual tori are maximal in the same connected matrix group. -/
private theorem exists_internal_comparison (M : DualModel F G L) (a : Choice F G)
    (A : GaloisEllipticTriple F L) (ha : (M.embed a).range ≤ A.D.dual) (b : Choice F A.H) :
    ∃ (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
        (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus) (x : ComplexGL L.n),
      x ∈ A.D.dual ∧ AdmissibleVia M A b a f x := by
  have hb := A.model.isDual b
  have hj := M.isDual a
  have hcent : A.galoisL.dual ⊓ Subgroup.centralizer ((M.embed a).range : Set _) =
      (M.embed a).range := by
    rw [A.dual_eq]
    have hle : A.D.dual ≤ L.dual := fun _ h => A.D.le h
    exact le_antisymm ((inf_le_inf_right _ hle).trans hj.2.2.2.1.le)
      (le_inf ha (hj.2.2.2.1.ge.trans inf_le_right))
  obtain ⟨p, w, hp⟩ := hb.2.2.1
  obtain ⟨p', w', hp'⟩ := hj.2.2.1
  have hs := DualRealization.isSplitTorus_algebraicClosure b.torus b.isMaximal.1
  have hs' := DualRealization.isSplitTorus_algebraicClosure a.torus a.isMaximal.1
  have : Module.Free ℤ (b.lattice K) := (IsSplitTorus.free_finite_cocharacterLattice hs).1
  have : Module.Finite ℤ (b.lattice K) := (IsSplitTorus.free_finite_cocharacterLattice hs).2
  have : Module.Free ℤ (a.lattice K) := (IsSplitTorus.free_finite_cocharacterLattice hs').1
  have : Module.Finite ℤ (a.lattice K) := (IsSplitTorus.free_finite_cocharacterLattice hs').2
  obtain ⟨x, hx, ℓ, hℓ⟩ := DualRealization.exists_latticeEquiv_of_conj_groups
    StandardModel.matrixMaximalTorusConjugacy (X := b.lattice K) (X' := a.lattice K)
    (G := A.galoisL.dual) (G' := A.galoisL.dual) A.model.algebraic A.connected 1
    (fun g => by simp) (Module.finBasis ℤ _) (Module.finBasis ℤ _)
    _ _ hb.1 hj.1 p p' w w' hp hp' hb.2.2.2.1 hcent
  obtain ⟨f, hf⟩ := DualRealization.exists_iso_of_cocharacterEquiv hs hs' ℓ
  rw [A.dual_eq] at hx
  refine ⟨f, x, hx, A.D.le hx, fun z => ?_⟩
  have he : dualPullback b a f.hom z = z.comp ℓ.toAddMonoidHom.toMultiplicative := by
    refine MonoidHom.ext fun v => ?_
    change z (Multiplicative.ofAdd (v.toAdd ≫ f.hom)) = z (Multiplicative.ofAdd (ℓ v.toAdd))
    rw [hf]
  dsimp only
  rw [he]
  simpa only [one_mul, inv_one, mul_one] using hℓ z

/-- The prescribed lift on the ambient torus lets us keep the conjugator
of a Galois translate in the endoscopic dual group. -/
private theorem translate_internal_comparison (M : DualModel F G L) (a : Choice F G)
    (A : GaloisEllipticTriple F L) (b : Choice F A.H)
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (hx : x ∈ A.D.dual) (h : AdmissibleVia M A b a f x)
    (σ : K ≃ₐ[F] K) {g : ComplexGL L.n} (hg : (g, σ) ∈ A.D.group)
    (hga : ∀ z, g * M.embed a z * g⁻¹ = M.embed a (PairLift.act a σ z)) :
    ∃ y ∈ A.D.dual, AdmissibleVia M A b a (GaloisConj.iso σ f) y := by
  obtain ⟨k, hk, hkb⟩ := A.exists_lift_embed b σ
  have hy : g * x * k⁻¹ ∈ A.D.dual := by
    have h1 : (x, (1 : Gal(AlgebraicClosure F/F))) ∈ A.D.group := hx
    have h2 := A.D.group.mul_mem (A.D.group.mul_mem hg h1) (A.D.group.inv_mem hk)
    change (g * x * k⁻¹, (1 : Gal(AlgebraicClosure F/F))) ∈ A.D.group
    convert h2 using 1
    refine Prod.ext rfl ?_
    simp
  refine ⟨_, hy, A.D.le hy, fun z => ?_⟩
  dsimp only
  rw [dualPullback_galoisConj, ← hkb]
  let v := z.comp (torusAction a σ).toAddMonoidHom.toMultiplicative
  have hv : PairLift.act a σ v = z := by
    refine MonoidHom.ext fun t => ?_
    change z (Multiplicative.ofAdd (torusAction a σ (torusAction a σ⁻¹ t.toAdd))) = z t
    rw [torusAction_apply_inv]
    rfl
  calc
    _ = g * (x * A.model.embed b (dualPullback b a f.hom v) * x⁻¹) * g⁻¹ := by
      dsimp only [v]; group
    _ = M.embed a z := by rw [h.2 v, hga, hv]

/-- Matrix torus conjugacy and internal Galois comparison give a stable
geometric isomorphism for torus descent. -/
theorem pairTorusComparison : PairTorusComparisonStatement := by
  intro F _ _ G L M a A ha hlift b
  obtain ⟨f, x, hx, h⟩ := exists_internal_comparison M a A ha b
  refine ⟨f, x, hx, h, fun σ => ?_⟩
  obtain ⟨g, hg, hga⟩ := hlift σ
  obtain ⟨y, hy, h'⟩ := translate_internal_comparison M a A b hx h σ hg hga
  let e := GaloisConj.iso σ f
  apply (A.model.compare b b (f ≪≫ e.symm)).mpr
  refine ⟨x⁻¹ * y, ?_, fun z => ?_⟩
  · rw [A.dual_eq]
    exact A.D.dual.mul_mem (A.D.dual.inv_mem hx) hy
  · let v := dualPullback a b e.inv z
    have h₁ : y * A.model.embed b z * y⁻¹ = M.embed a v := by
      have hz : dualPullback b a e.hom v = z := by
        rw [show v = _ from rfl, dualPullback_comp, e.hom_inv_id, dualPullback_id]
      rw [← hz, h'.2 v]
    have h₂ : x * A.model.embed b (dualPullback b b (f ≪≫ e.symm).hom z) * x⁻¹ =
        M.embed a v := by
      rw [Iso.trans_hom, ← dualPullback_comp]
      exact h.2 v
    rw [← h₂] at h₁
    calc
      _ = x⁻¹ * (y * A.model.embed b z * y⁻¹) * x := by group
      _ = _ := by rw [h₁]; group

end Langlands.Stabilization.Elliptic.GaloisTransfer
