import Langlands.Endoscopy.Weighted.FacetDescent

/-! # Tame coordinates of rational Lie vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k}

local notation "K" => SeparableClosure F

/-- The tame operator acting trivially on residues and on the chosen roots. -/
private def trivialOperator : TameOperator k := ⟨1, 1⟩

/-- The trivial tame operator realizes the identity of the tame field. -/
private theorem trivialOperator_realizes (B : TameFrame A) :
    (trivialOperator : TameOperator k).Realizes B 1 := by
  refine ⟨fun x => ⟨x, rfl, rfl⟩, fun e => ⟨1, ?_, ?_⟩⟩
  · simp
  · simp [trivialOperator, Langlands.Henniart.Laumon.TameRoots.component]

/-- An absolute Galois element fixing the tame field realizes the trivial operator. -/
private theorem realizedBy_of_fixes {σ : Gal(K/F)} (hσ : ∀ z : B.tameField, σ z.val = z.val) :
    (trivialOperator : TameOperator k).RealizedBy B σ :=
  ⟨1, trivialOperator_realizes B, fun z => hσ z⟩

/-- The coefficient action is the semilinear map induced by the automorphism. -/
private theorem smul_eq (σ : Gal(K/F)) (Y : Additive (lieKernel C.G K)) :
    σ • Y = lieKernelMapLinear C.G σ.toAlgHom Y := rfl

/-- A Galois element fixing the tame field acts on the split coordinates through
their values. -/
private theorem smul_expand (h : C.Realizes t) {σ : Gal(K/F)}
    (hσ : ∀ z : B.tameField, σ z.val = z.val) (X : ToralPoint D K) (z : R → K) :
    σ • C.expand (X, z) = C.expand ((galoisValues σ).comp X, fun a => σ (z a)) := by
  have h1 := h.tangent trivialOperator 1 (realizedBy_of_fixes (fun _ => rfl)) X
  have h2 := h.tangent trivialOperator σ (realizedBy_of_fixes hσ) X
  rw [one_smul] at h1
  have hw : weylPoint (t.weight trivialOperator) X = X :=
    (congrArg Prod.fst (C.expand.injective h1)).symm
  have hX : σ • C.expand (X, 0) = C.expand ((galoisValues σ).comp X, 0) := by
    rw [h2, changePoint, hw]
  have hz : σ • C.expand (0, z) = C.expand (0, fun a => σ (z a)) := by
    rw [C.roots, C.roots, smul_eq, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smulₛₗ]
    have ht := h.tame σ hσ a
    rw [smul_eq] at ht
    exact congrArg _ ht
  have hs : ∀ (X₁ : ToralPoint D K) (z₁ : R → K),
      C.expand (X₁, z₁) = C.expand (X₁, 0) + C.expand (0, z₁) := by
    intro X₁ z₁
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  calc σ • C.expand (X, z) = σ • (C.expand (X, 0) + C.expand (0, z)) := congrArg _ (hs X z)
    _ = σ • C.expand (X, 0) + σ • C.expand (0, z) := by
      rw [smul_eq, smul_eq, smul_eq, map_add]
    _ = C.expand ((galoisValues σ).comp X, 0) + C.expand (0, fun a => σ (z a)) := by
      rw [hX, hz]
    _ = _ := (hs _ _).symm

/-- Every chart realizing a transport admits tame coordinates on the rational
Lie algebra. -/
theorem coordinatesStatement : CoordinatesStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t h
  let Φ : RationalLie.Space C.G →+
      ToralPoint D (SeparableClosure F) × (R → SeparableClosure F) :=
    C.expand.symm.toLinearMap.toAddMonoidHom.comp
      (lieKernelMapLinear C.G (Algebra.ofId F (SeparableClosure F))).toAddMonoidHom
  have hΦ : ∀ X, C.expand (Φ X) = (GeometricLie.extend (SeparableClosure F) C.G X).val :=
    fun X => C.expand.apply_symm_apply _
  have hfix : ∀ X (σ : Gal(SeparableClosure F/F)), (∀ z : B.tameField, σ z.val = z.val) →
      (galoisValues σ).comp (Φ X).1 = (Φ X).1 ∧ ∀ a, σ ((Φ X).2 a) = (Φ X).2 a := by
    intro X σ hσ
    have e : C.expand ((galoisValues σ).comp (Φ X).1, fun a => σ ((Φ X).2 a)) =
        C.expand (Φ X) := by
      rw [← smul_expand h hσ, Prod.mk.eta, hΦ]
      exact (GeometricLie.extend (SeparableClosure F) C.G X).property σ
    have e' := C.expand.injective e
    exact ⟨congrArg Prod.fst e', fun a => congrFun (congrArg Prod.snd e') a⟩
  have hmem : ∀ w : SeparableClosure F, (∀ σ : Gal(SeparableClosure F/F),
      (∀ z : B.tameField, σ z.val = z.val) → σ w = w) → w ∈ B.tameField := by
    intro w hw
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact hw σ fun z => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ z.val z.property
  have h1 : ∀ X χ, (Φ X).1 χ ∈ B.tameField := fun X χ =>
    hmem _ fun σ hσ => LinearMap.congr_fun (hfix X σ hσ).1 χ
  have h2 : ∀ X a, (Φ X).2 a ∈ B.tameField := fun X a =>
    hmem _ fun σ hσ => (hfix X σ hσ).2 a
  let toral : RationalLie.Space C.G → ToralPoint D B.tameField := fun X =>
    { toFun := fun χ => ⟨(Φ X).1 χ, h1 X χ⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun n a => Subtype.ext (by simp) }
  refine ⟨{ coords := { toFun := fun X => (toral X, fun a => ⟨(Φ X).2 a, h2 X a⟩),
                         map_zero' := ?_, map_add' := ?_ },
            spec := ?_ }⟩
  · refine Prod.ext (LinearMap.ext fun χ => Subtype.ext ?_) (funext fun a => Subtype.ext ?_)
    · change (Φ 0).1 χ = 0
      simp
    · change (Φ 0).2 a = 0
      simp
  · intro X Y
    refine Prod.ext (LinearMap.ext fun χ => Subtype.ext ?_) (funext fun a => Subtype.ext ?_)
    · change (Φ (X + Y)).1 χ = (Φ X).1 χ + (Φ Y).1 χ
      simp
    · change (Φ (X + Y)).2 a = (Φ X).2 a + (Φ Y).2 a
      simp
  · intro X
    rw [← hΦ]
    rfl

end Langlands.Endoscopy.Weighted.Facet
