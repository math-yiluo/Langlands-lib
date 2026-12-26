import Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrix
import Langlands.Endoscopy.TwistedTransferFactor.ZCentreExactProof
import Langlands.Endoscopy.TwistedTransferFactor.ZPairInductionProof

/-! # Lifting matrix endoscopic data through the dual inclusion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology

namespace Langlands.Endoscopy.TwistedTransferFactor

open Parameter Generic Data Langlands.GroupScheme CentreLattice

universe u v w t

attribute [local instance] pointsTopology

namespace ZPair

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : EndoscopicDatum L a} {J : MatrixLGroup W}
  {F : Type v} [Field F] {E : Type v} [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H}
  {d : DualRealization D E z J} {P : Subgroup D.group}
  {Γ : Type w} [Group Γ] {σ : W →* Γ} {M : Type t} [AddCommGroup M]

/-- An element preserving the pinning over the identity acts trivially on the kernel. -/
theorem old_of_pinning (hP : PreservesPinning d P) (x : P) (hx : source D x = 1) :
    ∃ b, d.old b = ⟨x.val, hx⟩ := by
  change (⟨x.val, hx⟩ : (source D).ker) ∈ d.old.range
  rw [d.old_range, Subgroup.mem_center_iff]
  intro y
  let k : (source D).ker := ⟨x.val, hx⟩
  have he : y = k * y * k⁻¹ := by
    apply d.i_closed.injective
    have hm := hP x y (k * y * k⁻¹) (by
      change k.val * y.val = k.val * y.val * k.val⁻¹ * k.val
      rw [mul_assoc, inv_mul_cancel, mul_one])
    rwa [hx, map_one, one_mul, mul_one] at hm
  exact (congrArg (· * k) he).trans (by rw [mul_assoc, inv_mul_cancel, mul_one])

/-- The new centre is contained in the target kernel and commutes with the old group. -/
theorem new_central (d : DualRealization D E z J) (x : Points (New E z)) :
    target J (d.new x) = 1 ∧ ∀ h, Commute (d.new x) (d.i h) := by
  have hx : d.new x ∈ d.new.range := ⟨x, rfl⟩
  rw [d.new_range] at hx
  obtain ⟨k, hk, he⟩ := hx
  change k.val = d.new x at he
  rw [← he]
  refine ⟨k.property, fun h => ?_⟩
  exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hk ⟨d.i h, d.i_over h⟩).symm

namespace SplittingTorus

variable (T : SplittingTorus d P σ M)

abbrev splitKernel (P : Subgroup D.group) (σ : W →* Γ) :=
  (σ.comp ((source D).comp P.subtype)).ker

include T in
/-- Remove the trivial Weil lift. The resulting dual element centralizes the torus. -/
theorem matrix_mem (x : splitKernel P σ) : matrix D x.val.val ∈ T.torus.range := by
  have hx : σ (source D x.val) = 1 := x.property
  apply T.centralizer _ _ (T.trivial x.val hx)
  have hm := L.group.mul_mem (D.le x.val.val.property)
    (L.group.inv_mem (T.split (source D x.val) hx))
  change (matrix D x.val.val * (1 : ComplexGL L.n)⁻¹,
    source D x.val * (source D x.val)⁻¹) ∈ L.group at hm
  rw [inv_one, mul_one, mul_inv_cancel] at hm
  exact hm

/-- The matrix coordinate gives a continuous homomorphism to the torus. -/
theorem coordinates : ∃ f : splitKernel P σ →* Points M,
    Continuous f ∧ ∀ x, T.torus (f x) = matrix D x.val.val := by
  let K := splitKernel P σ
  let m : K →* ComplexGL L.n := (matrix D).comp (P.subtype.comp K.subtype)
  let g : K →* T.torus.range := m.codRestrict _ T.matrix_mem
  let e := MonoidHom.ofInjective T.embedding.injective
  let f := e.symm.toMonoidHom.comp g
  have he (x : K) : T.torus (f x) = matrix D x.val.val :=
    congrArg Subtype.val (e.apply_symm_apply (g x))
  refine ⟨f, T.embedding.continuous_iff.mpr ?_, he⟩
  rw [show T.torus ∘ f = fun x => matrix D x.val.val from funext he]
  exact continuous_fst.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp continuous_subtype_val))

/-- Compose the torus coordinates with a lift on integral character modules. -/
theorem extend [IsSepClosure F E] (hP : PreservesPinning d P) (T : SplittingTorus d P σ M) :
    ∃ ρ : splitKernel P σ →* Points (New E z), Continuous ρ ∧
      ∀ (x : splitKernel P σ) (hx : source D x.val.val = 1), d.new (ρ x) = d.i ⟨x.val.val, hx⟩ := by
  obtain ⟨l, _, hl, he⟩ := (zCentreLattice F E H z).2.2 M T.restrict T.surjective
  obtain ⟨f, hf, hcoord⟩ := T.coordinates
  refine ⟨(pull l).comp f, hl.comp hf, ?_⟩
  intro x hx
  obtain ⟨b, hb⟩ := old_of_pinning hP x.val hx
  have hfb : f x = pull T.restrict b := by
    apply T.embedding.injective
    rw [hcoord]
    have h := DFunLike.congr_fun T.old_eq b
    simp only [MonoidHom.comp_apply, hb] at h
    exact h.symm
  rw [MonoidHom.comp_apply, hfb, ← hb]
  exact (congrArg d.new (DFunLike.congr_fun he b)).trans (DFunLike.congr_fun d.agree b)

end SplittingTorus

end ZPair

open ZPair

/-- Existence and closedness for a matrix realization of the dual data. -/
theorem zPairMatrix : ZPairMatrixStatement.{u,v,w,t} := by
  intro W _ _ _ L a D F E _ _ _ _ H z J d
  obtain ⟨c, hc, h⟩ := D.split
  let c' := c.codRestrict D.group fun w => (h w).1
  have hc' : Continuous c' := hc.subtype_mk _
  have hs : ∀ w, source D (c' w) = w := fun w => (h w).2
  have hp : Continuous (source D) := continuous_snd.comp continuous_subtype_val
  have hq : Continuous (target J) := continuous_snd.comp continuous_subtype_val
  constructor
  · intro ξ
    exact ((zPairMap.{u,u,u,u} (source D) (target J) hp hq d.i d.i_closed d.i_over
      c' hc' hs).2 ξ.ξ ξ.isMap).2.1
  intro P hP hpin Γ _ _ _ _ σ hσ hsur _ _ hact M _ _ _ T hlift
  obtain ⟨ρ, hρ, he⟩ := T.extend hpin
  let := points_group (New E z)
  obtain ⟨ξ, hξ, _⟩ := zPairInduction (source D) (target J) hp hq d.i d.i_closed d.i_over
    c' hc' hs P hP d.s d.s_continuous d.s_over hpin σ hσ hsur hlift d.new
    d.new_closed.continuous d.new_closed.injective (fun x => (new_central d x).1)
    (fun x => (new_central d x).2) hact ρ hρ he
  exact ⟨⟨ξ, hξ⟩⟩

end Langlands.Endoscopy.TwistedTransferFactor
