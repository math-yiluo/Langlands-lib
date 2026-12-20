import Langlands.Endoscopy.Weighted.OrdinaryKernel
import Langlands.Endoscopy.Nonstandard.PairedRootData

/-! # Reindexing ordinary classes by common cocharacter lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Representation

variable {Y V W C C' : Type*} [AddCommGroup Y] [AddCommGroup V] [AddCommGroup W]
  {L : Submodule ℤ Y} {q : Y →ₗ[ℤ] V} {r : Y →ₗ[ℤ] W} {f : C → V} {g : C' → W}

/-- The ordinary labels on a fixed quasi-split group, presented by a lattice
projection `q` and the Levi coroot lattice `L`. -/
def IsOrdinaryIndex (L : Submodule ℤ Y) (q : Y →ₗ[ℤ] V) (f : C → V) : Prop :=
  Function.Injective f ∧ ∀ δ, (∃ c, f c = δ) ↔
    δ ∈ Submodule.torsion ℤ V ∧ ∃ y ∈ L, q y = δ

namespace IsOrdinaryIndex

theorem exists_lift (hf : IsOrdinaryIndex L q f) (c : C) :
    ∃ y ∈ L, q y = f c :=
  ((hf.2 _).mp ⟨c, rfl⟩).2

private theorem transfer (hf : IsOrdinaryIndex L q f) (hg : IsOrdinaryIndex L r g)
    (h : ∀ x y, q x = q y ↔ r x = r y) (c : C) :
    ∃ c', ∀ y, q y = f c ↔ r y = g c' := by
  obtain ⟨ht, z, hz, he⟩ := (hf.2 _).mp ⟨c, rfl⟩
  have ht' : r z ∈ Submodule.torsion ℤ W := by
    rw [← he] at ht
    obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp ht
    refine (Submodule.mem_torsion_iff _).mpr ⟨n, ?_⟩
    change (n.val : ℤ) • r z = 0
    rw [← map_smul, ← map_zero r, ← h, map_smul, map_zero]
    exact hn
  obtain ⟨c', hc'⟩ := (hg.2 _).mpr ⟨ht', z, hz, rfl⟩
  exact ⟨c', fun y => by rw [hc', ← he, h]⟩

/-- Matching the relations between lifts matches the classes bijectively.
Every lift of either class then represents the other one. -/
theorem equiv (hf : IsOrdinaryIndex L q f) (hg : IsOrdinaryIndex L r g)
    (h : ∀ x y, q x = q y ↔ r x = r y) :
    ∃ e : C ≃ C', ∀ c y, q y = f c ↔ r y = g (e c) := by
  choose a ha using hf.transfer hg h
  choose b hb using hg.transfer hf (fun x y => (h x y).symm)
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · intro c
    obtain ⟨y, _, hy⟩ := hf.exists_lift c
    exact hf.1 (((hb (a c) y).mp ((ha c y).mp hy)).symm.trans hy)
  · intro c
    obtain ⟨y, _, hy⟩ := hg.exists_lift c
    exact hg.1 (((ha (b c) y).mp ((hb c y).mp hy)).symm.trans hy)

end IsOrdinaryIndex

section Actions

variable {Γ Δ : Type*} [Group Γ] [Group Δ]
  (ρ : Representation ℤ Γ V) (σ : Representation ℤ Δ W)
  (e : Y ≃ₗ[ℤ] V) (d : Y ≃ₗ[ℤ] W)

/-- The cocharacter action in given lattice coordinates. -/
def cocharacterAction (γ : Γ) : Y →ₗ[ℤ] Y :=
  e.symm.toLinearMap.comp ((ρ γ).comp e.toLinearMap)

private theorem coinvariants_eq_of_subset
    (h : Set.range (cocharacterAction ρ e) ⊆ Set.range (cocharacterAction σ d))
    (x y : Y) (hxy : Coinvariants.mk ρ (e x) = Coinvariants.mk ρ (e y)) :
    Coinvariants.mk σ (d x) = Coinvariants.mk σ (d y) := by
  let p := (Coinvariants.mk σ).comp (e.symm.trans d).toLinearMap
  have hp (γ : Γ) : p.comp (ρ γ) = p := by
    obtain ⟨δ, hδ⟩ := h (Set.mem_range_self γ)
    ext v
    obtain ⟨z, rfl⟩ := e.surjective v
    change Coinvariants.mk σ (d (cocharacterAction ρ e γ z)) =
      Coinvariants.mk σ (d (e.symm (e z)))
    rw [← hδ]
    simp [cocharacterAction]
  have he := congrArg (Coinvariants.lift ρ p hp) hxy
  simpa only [Coinvariants.lift_mk, p, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using he

theorem coinvariants_eq_iff_of_range
    (h : Set.range (cocharacterAction ρ e) = Set.range (cocharacterAction σ d))
    (x y : Y) :
    Coinvariants.mk ρ (e x) = Coinvariants.mk ρ (e y) ↔
      Coinvariants.mk σ (d x) = Coinvariants.mk σ (d y) :=
  ⟨coinvariants_eq_of_subset ρ σ e d h.le x y, coinvariants_eq_of_subset σ ρ d e h.ge x y⟩

end Actions

namespace GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois RationalLie StableOrbit LocalDuality Nonstandard
open scoped CategoryTheory.MonObj

universe u

/-- The kernel description in geometric coordinates yields the ordinary
index in the integral cocharacter lattice of the common datum. -/
theorem isOrdinaryIndex (H : OrdinaryKernelStatement.{u})
    {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom] [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (hM : IsQuasiSplit M) (x : Space M)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j) (hm : IsMaximalTorus j)
    {I : Type u} (P : RootDatum I (characterLattice (baseChanged F K T))
      (cocharacterLattice (baseChanged F K T)))
    (hP : IsGeometricDatum F K T M hM.isConnectedReductive j P)
    (d : TorusH1 F K T ≃* TorusClasses F K T) (hd : IsTorusClassMap F K T d)
    (A : LieClassPoints (Points K M) (extend K M x))
    {D : BasedDatum} (S : Set D.I) (e : D.Y ≃ₗ[ℤ] cocharacterLattice (baseChanged F K T))
    (he : e '' (D.datum.coroot '' S) = Set.range P.coroot) :
    IsOrdinaryIndex (Submodule.span ℤ (D.datum.coroot '' S))
      ((Coinvariants.mk (torusAction F K T)).comp e.toLinearMap)
      (ordinaryClass K M x j hj A d) := by
  have hL : (Submodule.span ℤ (D.datum.coroot '' S)).map e.toLinearMap = P.corootSpan ℤ := by
    rw [Submodule.map_span]
    exact congrArg (Submodule.span ℤ) he
  refine ⟨ordinaryClass_injective, fun δ => ?_⟩
  unfold ordinaryClass
  rw [H F K M hM x T hT j hj hm P hP d hd A δ, ← hL]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, heq⟩
    exact ⟨y, hy, heq⟩
  · rintro ⟨y, hy, heq⟩
    exact ⟨e y, ⟨y, hy, rfl⟩, heq⟩

end GeometricLie
end Langlands.Endoscopy.Weighted
