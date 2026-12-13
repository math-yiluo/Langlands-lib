import Langlands.Representation.RealReductive.Vogan.FiniteLieCharacterQuotient
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCoinductionFiltration

/-! # Central lowering through a finite-dimensional Levi layer -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.VoganThetaParabolic

open Langlands.Algebra Langlands.Algebra.HarishChandra
open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (Q : VoganThetaParabolic R)
  (p : R.envelopingCenter →ₐ[ℂ] Q.levi.group.envelopingCenter)
  {W : Type w} [AddCommGroup W] [Module ℂ W]
  (π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
  (S T : Submodule ℂ W)
  {V : Type w''} [AddCommGroup V] [Module ℂ V]
  (τ : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (q : S →ₗ[ℂ] V)

/-- Separation from every nonzero scalar-character Lie subquotient
of a finite-dimensional layer suffices to lower through that layer. -/
def ThetaParabolicFiniteLayerStatement : Prop :=
  ∀ [FiniteDimensional ℂ V],
  (∀ z : R.envelopingCenter, z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
    generatorRightIdeal Q.ambientNilradical) →
  (∀ X (x : S), ∃ h : π X x.val ∈ S, q ⟨π X x.val, h⟩ = τ (Q.projection X) (q x)) →
  (∀ x, q x = 0 → x.val ∈ T) →
  (∀ (U : Submodule ℂ V) (Y : Type w'') [AddCommGroup Y] [Module ℂ Y]
      [FiniteDimensional ℂ Y] [Nontrivial Y]
      (ξ : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y) (f : U →ₗ[ℂ] Y)
      (ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ), Function.Surjective f →
    (∀ X (x : U), ∃ h : τ X x.val ∈ U, f ⟨τ X x.val, h⟩ = ξ X (f x)) →
    HasSpecifiedInfinitesimalCharacter Q.levi.group ξ ψ → χ ≠ ψ.comp p) →
  CoinductionCenterLowers.{u,v,w,w'} Q π χ S T

theorem thetaParabolicFiniteLayer :
    ThetaParabolicFiniteLayerStatement.{u,v,w,w',w''} Q p π χ S T τ q := by
  intro _ hp hq hker hsep
  let A (U : Submodule ℂ V) := (U.comap q).map S.subtype
  have mem (U : Submodule ℂ V) (x : W) : x ∈ A U ↔ ∃ h : x ∈ S, q ⟨x, h⟩ ∈ U := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h, rfl⟩
  suffices lower : ∀ U : Submodule ℂ V, (∀ X, ∀ x ∈ U, τ X x ∈ U) →
      CoinductionCenterLowers.{u,v,w,w'} Q π χ (A U) T by
    have he : A ⊤ = S := by
      ext x
      simp only [mem, Submodule.mem_top, exists_prop, and_true]
    rw [← he]
    exact lower ⊤ (fun _ _ _ => Submodule.mem_top)
  intro U hu
  generalize hn : Module.finrank ℂ U = n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    rcases subsingleton_or_nontrivial U with hs | hU
    · refine ⟨1, map_one χ, fun C f _ hf x => ?_⟩
      obtain ⟨hx, hy⟩ := (mem U _).mp (hf (lift ℂ C.lieAction (1 : R.envelopingCenter).val x))
      exact hker ⟨_, hx⟩ (congrArg Subtype.val (Subsingleton.elim (⟨_, hy⟩ : U) 0))
    let ρ := BGChase.restrictLie τ U hu
    obtain ⟨Y, _, _, _, _, ξ, f, ψ, hsurj, hf, hψ⟩ := finiteLieCharacterQuotient Q.levi.group ρ
    have hne := hsep U Y ξ f ψ hsurj (fun X x => ⟨hu X x x.property, hf X x⟩) hψ
    let B := (LinearMap.ker f).map U.subtype
    have memB (x : V) : x ∈ B ↔ ∃ h : x ∈ U, f ⟨x, h⟩ = 0 := by
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx, h⟩
        exact ⟨⟨x, hx⟩, h, rfl⟩
    have hb (X) (x) (hx : x ∈ B) : τ X x ∈ B := by
      obtain ⟨h, he⟩ := (memB x).mp hx
      refine (memB _).mpr ⟨hu X x h, (hf X ⟨x, h⟩).trans ?_⟩
      rw [he, map_zero]
    have hlt : B < U := by
      refine lt_of_le_not_ge (fun x hx => ((memB x).mp hx).choose) ?_
      intro hle
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      obtain ⟨x, rfl⟩ := hsurj y
      exact hy ((memB _).mp (hle x.property)).choose_spec
    have hdim := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hn] at hdim
    refine CoinductionCenterLowers.trans (T := A B) ?_ (ih _ hdim B hb rfl)
    let l : A U →ₗ[ℂ] S := (A U).subtype.codRestrict S (fun x => ((mem U _).mp x.property).choose)
    let g : A U →ₗ[ℂ] U := (q.comp l).codRestrict U (fun x => ((mem U _).mp x.property).choose_spec)
    apply thetaParabolicCoinductionFiltration Q p (ξ.comp Q.projection) ψ π χ (A U) (A B)
      (f.comp g) hp _ _ _ _ hne
    · intro X x
      obtain ⟨h, he⟩ := hq X (l x)
      have hg : π X x.val ∈ A U := (mem U _).mpr ⟨h, he.symm ▸ hu (Q.projection X) _ (g x).property⟩
      have eg : g ⟨π X x.val, hg⟩ = ρ (Q.projection X) (g x) := Subtype.ext he
      exact ⟨hg, (congrArg f eg).trans (hf _ _)⟩
    · intro x hx
      exact (mem B _).mpr ⟨(l x).property, (memB _).mpr ⟨(g x).property, hx⟩⟩
    · intro X hX
      change Q.projection X = 0 at hX
      change ξ (Q.projection X) = 0
      rw [hX, map_zero]
    · have hξ : (ξ.comp Q.projection).comp Q.leviToLie = ξ := by
        ext X y
        exact congrArg (fun Z => ξ Z y) (Q.projectionOnLevi X)
      rw [hξ]
      exact hψ

#check ThetaParabolicFiniteLayerStatement

end Langlands.RealReductive.VoganThetaParabolic
