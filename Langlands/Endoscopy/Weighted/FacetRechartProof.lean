import Langlands.Endoscopy.Weighted.FacetRechartWords
import Langlands.Endoscopy.Weighted.FacetWeightImageProof

/-! # Ambient descent after a paired geometric change of torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Rechart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Facet.affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

variable {C : Chart R P} {E : Chart R Q}

/-- The adjoint action on one root line with its leading term specified. -/
def OnLine (C : Chart R P) (n : Points K C.G) (a b : R) (s : ℚ) (u : (AlgebraicClosure k)ˣ) : Prop :=
  ∃ c : P.graded.piece s, P.graded.reduce s c = u ∧ adjoint C.G K n (C.root a) = c.val.val • C.root b

theorem Paired.lines {n : Points K C.G} {m : Points K' E.G} {w : D.X ≃ₗ[ℤ] D.X}
    (hn : Paired C E n m w) {a b : R} (he : w (D.datum.root a) = D.datum.root b) :
    ∃ (s : ℚ) (u : (AlgebraicClosure k)ˣ), OnLine C n a b s u ∧ OnLine E m a b s u := by
  obtain ⟨b', hb', _, _, ⟨s, u, ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, h₁, h₂⟩ := hn.roots a
  have hb : b' = b := Subtype.ext (D.datum.root.injective (hb'.symm.trans he))
  subst b'
  exact ⟨s, u, ⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩

/-- Apply the correction at the image root of the original transport. -/
def corrected (t c : Transport R k) : Transport R k where
  weight τ := c.weight τ * t.weight τ
  index τ := (t.index τ).trans (c.index τ)
  root τ a := by rw [LinearEquiv.mul_apply, t.root, c.root, Equiv.trans_apply]
  shift τ a := t.shift τ a + c.shift τ (t.index τ a)
  residue τ a := t.residue τ a * c.residue τ (t.index τ a)

private theorem root_rechart (g : Points K C.G) (a : R) :
    (C.rechart g).root a = adjoint C.G K g (C.root a) := by
  change adjoint C.G K (g * C.g) (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.raw a)) = _
  rw [map_mul, Module.End.mul_apply, Chart.root]

private theorem galois_adjoint (σ : Gal(K/F)) (g : Points K C.G) (X : Additive (lieKernel C.G K)) :
    σ • adjoint C.G K g X = adjoint C.G K (σ • g) (σ • X) := adjoint_naturality C.G σ.toAlgHom g X

/-- Evaluation of a wild-fixed point does not depend on the chosen realizer. -/
private theorem galois_point {g : Points K C.G} (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    {τ : TameOperator k} {σ σ₀ : Gal(K/F)} (hσ : τ.RealizedBy B σ) (h₀ : τ.RealizedBy B σ₀) :
    σ • g = g * (g⁻¹ * (σ₀ • g)) := by
  rw [mul_inv_cancel_left]
  calc σ • g = σ₀ • ((σ₀⁻¹ * σ) • g) := by rw [smul_smul, mul_inv_cancel_left]
    _ = σ₀ • g := by rw [hg _ (mem_fixing_of_realizedBy hσ h₀)]

/-- Compose absolute descent with the action of the geometric coboundary. -/
theorem realizes {g : Points K C.G} {t : Transport R k} (ht : C.Realizes t)
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    (σ₀ : TameOperator k → Gal(K/F)) (h₀ : ∀ τ : TameOperator k, τ.RealizedBy B (σ₀ τ))
    (c : Transport R k)
    (hc : ∀ τ, Acts C (g⁻¹ * (σ₀ τ • g)) (c.weight τ))
    (hl : ∀ τ a, OnLine C (g⁻¹ * (σ₀ τ • g)) a (c.index τ a) (c.shift τ a) (c.residue τ a)) :
    (C.rechart g).Realizes (corrected t c) where
  torus τ σ hσ h := by
    obtain ⟨b, hb, vb⟩ := ht.torus τ σ hσ h
    obtain ⟨d, hd, vd⟩ := (hc τ).torus b
    refine ⟨d, ?_, fun χ => ?_⟩
    · rw [Chart.rechart_point, Chart.rechart_point, smul_mul', smul_mul', smul_inv', hb,
        galois_point (C := C) hg hσ (h₀ τ), ← hd]
      group
    · exact (vb χ).trans (congrArg Units.val (vd (t.weight τ χ)).symm)
  tangent τ σ hσ X := by
    rw [Chart.rechart_expand, Chart.rechart_expand, galois_adjoint (C := C), ht.tangent τ σ hσ,
      galois_point (C := C) hg hσ (h₀ τ), map_mul, Module.End.mul_apply, (hc τ).tangent]
    rfl
  multiplier τ σ hσ a := by
    obtain ⟨x, hx, ex⟩ := ht.multiplier τ σ hσ a
    obtain ⟨y, hy, ey⟩ := hl τ (t.index τ a)
    refine ⟨⟨x.val * y.val, LiftGrade.mul_mem_piece P rfl x.property y.property⟩, ?_, ?_⟩
    · exact (LiftGrade.reduce_mul P rfl x y).trans (by rw [hx, hy]; rfl)
    · rw [root_rechart, root_rechart, galois_adjoint (C := C), ex,
        galois_point (C := C) hg hσ (h₀ τ), map_mul, Module.End.mul_apply, map_smul, ey,
        smul_smul, map_smul]
      rfl
  tame σ hσ a := by
    have hfix : σ ∈ B.tameField.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz => hσ ⟨z, hz⟩
    rw [root_rechart, galois_adjoint (C := C), hg _ hfix, ht.tame σ hσ]

private theorem map_fixed {M : Chart S P} (i : M.G ⟶ C.G) {g : Points K M.G}
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g) :
    ∀ σ ∈ B.tameField.fixingSubgroup, σ • (g ≫ i.hom.hom) = g ≫ i.hom.hom := by
  intro σ hσ
  rw [← Chart.Restricts.galois_comp (C := C) (E := M), hg _ hσ]

/-- Choose common correction data and read each side independently in its own field. -/
theorem joint {g : Points K C.G} {g' : Points K' E.G} {t : Transport R k}
    (ht : C.Realizes t) (ht' : E.Realizes t)
    (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    (hg' : ∀ σ ∈ B'.tameField.fixingSubgroup, σ • g' = g')
    (hp : ∀ (τ : TameOperator k) (σ : Gal(K/F)) (σ' : Gal(K'/L)),
      τ.RealizedBy B σ → τ.RealizedBy B' σ' → ∃ w ∈ leviWeyl D S,
        Paired C E (g⁻¹ * (σ • g)) (g'⁻¹ * (σ' • g')) w) :
    ∃ s : Transport R k, (C.rechart g).Realizes s ∧ (E.rechart g').Realizes s ∧
      ∀ τ, (t.weight τ).symm.trans (s.weight τ) ∈ leviWeyl D S := by
  choose σ hσ using WeightImage.exists_realizer B
  choose σ' hσ' using WeightImage.exists_realizer B'
  choose w hw using fun τ => hp τ (σ τ) (σ' τ) (hσ τ) (hσ' τ)
  choose e he using fun τ => (hw τ).2.index
  choose d u hu using fun τ a => (hw τ).2.lines (he τ a)
  let c : Transport R k := ⟨w, e, he, d, u⟩
  refine ⟨corrected t c, realizes ht hg σ hσ c (fun τ => (hw τ).2.left) (fun τ a => (hu τ a).1),
    realizes ht' hg' σ' hσ' c (fun τ => (hw τ).2.right) (fun τ a => (hu τ a).2), fun τ => ?_⟩
  change w τ * t.weight τ * (t.weight τ)⁻¹ ∈ leviWeyl D S
  rw [mul_inv_cancel_right]
  exact (hw τ).1

end Langlands.Endoscopy.Weighted.Facet.Rechart

namespace Langlands.Endoscopy.Weighted.Facet

open Rechart

universe i x y r u v

/-- Paired transporters in a subgroup induce the same absolute descent data on
both ambient charts, with correction in the Weyl group of the subgroup. -/
theorem facetRechart : FacetRechartStatement.{i,x,y,r,u,v} := by
  intro D R S k _ _ N hp hr F _ _ _ _ L _ _ _ _ A B P A' B' Q C E U W t hC hE ht ht'
    M M' h i j hi hj g g' hg
  exact joint (S := S) ht ht' (map_fixed (C := C) (M := M) i hg.1)
    (map_fixed (C := E) (M := M') j hg.2.1)
    (fun _ _ _ hs hs' => paired_coboundary hp hr hC hE hi hj hg hs hs')

end Langlands.Endoscopy.Weighted.Facet
