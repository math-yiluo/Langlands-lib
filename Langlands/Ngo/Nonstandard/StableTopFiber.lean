import Langlands.Ngo.Nonstandard.StableTop
import Langlands.Ngo.Nonstandard.ProperStableSupport
import Langlands.Geometry.Perverse.GeometricDetectionProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeConstructible

/-! # The component trace on geometric fibres of the ordinary top -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

universe u v w z w' z'
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry

section Additive
variable {C : Type w} [Category.{z} C] [Preadditive C]
    {D : Type w'} [Category.{z'} D] [Preadditive D]
    {Γ : Type v} [Group Γ] [Fintype Γ] {B T : C}

/-- An additive functor preserves the universal property of the invariants
when the order is invertible on the original object. -/
theorem factor_invariant_map (F : C ⥤ D) [F.Additive] (τ : Γ →* End T) (i : B ⟶ T)
    (univ : ∀ (Y : C) (a : Y ⟶ T), (∀ g, a ≫ (τ g).asHom = a) → ∃ b : Y ⟶ B, b ≫ i = a)
    (hT : IsIso (Fintype.card Γ • 𝟙 T)) (Z : D) (a : Z ⟶ F.obj T)
    (fix : ∀ g, a ≫ F.map (τ g).asHom = a) : ∃ b : Z ⟶ F.obj B, b ≫ F.map i = a := by
  obtain ⟨q, hq⟩ := univ T (∑ g, (τ g).asHom) (by
    intro g
    rw [Preadditive.sum_comp]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun t => by
      change (τ t).asHom ≫ (τ g).asHom = (τ (g * t)).asHom
      rw [map_mul]; rfl)
  let n := Fintype.card Γ
  let p := inv (n • 𝟙 T) ≫ q
  have hp : n • p = q := by
    change n • (inv (n • 𝟙 T) ≫ q) = q
    rw [← Preadditive.nsmul_comp, ← Category.id_comp (inv (n • 𝟙 T)),
      ← Preadditive.nsmul_comp, IsIso.hom_inv_id, Category.id_comp]
  have : IsIso (n • 𝟙 (F.obj T)) := by
    rw [← F.map_id, ← F.map_nsmul]
    infer_instance
  refine ⟨a ≫ F.map p, (cancel_mono (n • 𝟙 (F.obj T))).mp ?_⟩
  simp only [Preadditive.comp_nsmul, Category.comp_id]
  rw [← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul, ← F.map_nsmul, hp,
    Category.assoc, ← F.map_comp, hq, F.map_sum, Preadditive.comp_sum]
  simp only [fix, Finset.sum_const, Finset.card_univ, n]

end Additive

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- The trace is global, while the choice of component generator is local to
each geometric fibre. -/
def HasFiberOrbitTrace {X : Scheme.{u}} {Γ : Type v} [Group Γ] {T : Modules ℓ X}
    (τ : Γ →* End T) (tr : T ⟶ Mod.regular (coeff ℓ X)) : Prop :=
  ∀ x : X, let F := fiber ℓ X x
    ∃ e, HasOrbitTrace ((F.mapEnd T).comp τ) e (F.map tr)

section Geometric
variable {K : Type u} [Field K] [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {S : Over (Spec (.of K))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    {Γ : Type v} [CommGroup Γ] [Fintype Γ]

/-- Fibrewise orbit presentations make the stable ordinary summand constant.
Both source and target of the restricted trace are constructible. -/
theorem stableTopConstant_of_fibers {A C : Db ℓ S.left} {n : ℤ}
    {τ : Γ →* End ((ordinary ℓ S.left n).obj A)}
    {tr : (ordinary ℓ S.left n).obj A ⟶ Mod.regular (coeff ℓ S.left)}
    (h : HasFiberOrbitTrace τ tr)
    (piece : IsCharacterPiece ℓ S 1 (ordinary ℓ S.left n) A τ ((ordinary ℓ S.left n).obj C)) :
    Nonempty ((ordinary ℓ S.left n).obj C ≅ Mod.regular (coeff ℓ S.left)) ∧
    IsLocallyFree (coeff ℓ S.left) ((ordinary ℓ S.left n).obj C) := by
  obtain ⟨r, fix, univ⟩ := piece
  simp only [MonoidHom.one_apply, Units.val_one, supportScalar_one, CategoryTheory.Functor.map_id,
    Category.comp_id] at fix univ
  have hl : IsLocallyFree (coeff ℓ S.left) (Mod.regular (coeff ℓ S.left)) :=
    IsLocallyFree.of_iso (adicSheafEquivCondensedModUnitIso ℓ S.left)
      (isAdicLisseSheaf_adicConstantSheaf S.left).isLocallyFree
  have : IsIso (r.i ≫ tr) := by
    apply (isIso_iff_fibers ℓ _ _ _ (ordinary_constructible ℓ C n)
      hl.isConstructibleModuleObject).mpr
    intro x
    let F := fiber ℓ S.left x
    have hc (T : Modules ℓ S.left) : IsIso (Fintype.card Γ • 𝟙 (F.obj T)) := by
      have := isIso_nsmul_module_id T _ (Fintype.card_ne_zero (α := Γ))
      rw [← F.map_id, ← F.map_nsmul]
      infer_instance
    obtain ⟨e, he⟩ := h x
    rw [Functor.map_comp]
    apply he.isIso_trace (r.map F).i _ _ (hc _) (hc _)
    · intro g
      change F.map r.i ≫ F.map (τ g).asHom = F.map r.i
      rw [← F.map_comp, fix]
    · exact factor_invariant_map F τ r.i univ (isIso_nsmul_module_id _ _ Fintype.card_ne_zero)
  exact ⟨⟨asIso (r.i ≫ tr)⟩, hl.of_iso (asIso (r.i ≫ tr)).symm⟩

end Geometric

namespace PerverseAction
attribute [local instance] PerverseAction.group PerverseAction.finite

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    {U B Y : Scheme.{u}}

local instance : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩

/-- Use the component description on geometric fibres to supply the lisse
top for every corrected stable summand of the pointed action. -/
theorem hasPointedAction_of_fibers (D : PerverseAction.{u,v} ℓ X)
    (h : HasMiddleCut ℓ (geometricFiberOver X).left 0) (s d : ℕ)
    (p : B ⟶ Y) (Δ : GeometricDeltaFunction Y) (b : (geometricFiberOver X).left ⟶ B)
    (j : U ⟶ (geometricFiberOver X).left) :
    let S := geometricFiberOver X
    let A := D.geometricTotal
    let _ := Fintype.ofFinite D.Γ
    EquivariantReflection ℓ h A s d (D.geometricAction h) →
    ∀ (φ : D.Γ → End A) (τ : D.Γ →* End ((ordinary ℓ S.left (2 * (d : ℤ))).obj A)),
    (∀ n g, (perverseCohomology ℓ S.left h n).mapEnd A (φ g) = D.geometricAction h n g) →
    (∀ g, (ordinary ℓ S.left (2 * (d : ℤ))).mapEnd A (φ g) = τ g) →
    ∀ tr, HasFiberOrbitTrace τ tr →
    let e := characterAverage ℓ S 1 φ
    (∀ (C : Db ℓ S.left) (r : Retract C A) (m : ℕ),
      End.of (r.r ≫ r.i) = 1 - (1 - e ^ (m + 1)) ^ (m + 1) →
      CharacterRealization ℓ S h 1 A C d (D.geometricAction h) τ →
      PointedFreeAction h C d p Δ b j) → D.HasPointedAction h s d p Δ b j := by
  intro S A inst reflection φ τ hφ hτ tr trace e free
  refine ⟨reflection, φ, τ, hφ, hτ, ?_⟩
  intro _ C r m he real
  exact ⟨(stableTopConstant_of_fibers trace real.2.2).2, free C r m he real⟩

end PerverseAction
end Langlands.Ngo.Nonstandard
