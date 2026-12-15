import Langlands.Representation.RealReductive.Vogan.ThetaParabolicCoinductionQuotient
import Langlands.Representation.RealReductive.Vogan.ThetaParabolicFiniteLayer

/-! # Lowering covariant maps through finite Levi layers -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Algebra Langlands.Algebra.HarishChandra
open Langlands.Archimedean HarishChandraPair UniversalEnvelopingAlgebra
open EnvelopingCentralLift Langlands.Archimedean.InfinitesimalCharacter
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (Q : VoganThetaParabolic R)
  {W : Type} [AddCommGroup W] [Module ℂ W]
  (π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
local notation "E" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "Z" => R.envelopingCenter

/-- A central element of value one at the desired character takes covariant
maps valued in `S` into the maps valued in `T` by right translation. -/
def CovariantLowers (S T : Submodule ℂ W) : Prop :=
  ∃ z : Z, χ z = 1 ∧ ∀ f : E →ₗ[ℂ] W, Covariant Q.lie π f →
    (∀ u, f u ∈ S) → ∀ u, f (u * z.val) ∈ T

theorem CovariantLowers.refl (S : Submodule ℂ W) : CovariantLowers Q π χ S S :=
  ⟨1,map_one χ,fun _ _ hf _ => hf _⟩

theorem CovariantLowers.trans {Q : VoganThetaParabolic R}
    {π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W} {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
    {S T U : Submodule ℂ W} (h : CovariantLowers Q π χ S T) (g : CovariantLowers Q π χ T U) :
    CovariantLowers Q π χ S U := by
  obtain ⟨z,hz,h⟩ := h
  obtain ⟨y,hy,g⟩ := g
  refine ⟨y*z,by rw [map_mul,hy,hz,one_mul],?_⟩
  intro f hf hS u
  let t := f.comp (LinearMap.mulRight ℂ z.val)
  have ht : Covariant Q.lie π t := by
    intro A x
    simp only [t, LinearMap.comp_apply,LinearMap.mulRight_apply,mul_assoc,hf A]
  change f (u * (y.val * z.val)) ∈ U
  rw [← mul_assoc]
  exact g t ht (h f hf hS) u

theorem CovariantLowers.kills {W₀ W : ModuleRep.{0,0,0} Q.parabolicPair}
    (a : W.Space →ₗ[ℂ] W₀.Space)
    (h : CovariantLowers Q W.lieAction χ (LinearMap.ker a) ⊥) :
    ∃ z : Z, χ z = 1 ∧ KillsCovariantKernel Q W₀ W a z := by
  obtain ⟨z,hz,h⟩ := h
  refine ⟨z,hz,?_⟩
  intro f hf ha
  have h₁ := h f hf (fun u => LinearMap.congr_fun ha u) 1
  rw [one_mul] at h₁
  exact h₁

open private center_separates from Langlands.Representation.RealReductive.Vogan.ThetaParabolicCoinductionFiltration

variable (p : R.envelopingCenter →ₐ[ℂ] Q.levi.group.envelopingCenter)
  {V : Type} [AddCommGroup V] [Module ℂ V]

private theorem covariantScalarLayer (ξ : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ)
    (π : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ W) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (S T : Submodule ℂ W) (q : S →ₗ[ℂ] V)
    (hp : ∀ z : Z, z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
      generatorRightIdeal Q.ambientNilradical)
    (hq : ∀ X (x : S), ∃ h : π X x.val ∈ S, q ⟨π X x.val, h⟩ = ξ X (q x))
    (hker : ∀ x, q x = 0 → x.val ∈ T)
    (hnil : ∀ X ∈ Q.nilradical, ξ X = 0)
    (hψ : HasSpecifiedInfinitesimalCharacter Q.levi.group (ξ.comp Q.leviToLie) ψ)
    (hne : χ ≠ ψ.comp p) : CovariantLowers Q π χ S T := by
  obtain ⟨z,hz,hzero⟩ := center_separates χ (ψ.comp p) hne
  refine ⟨z,hz,?_⟩
  intro f hf hS u
  let g := q.comp (f.codRestrict S hS)
  have hg : Covariant Q.lie ξ g := by
    intro X y
    obtain ⟨h, he⟩ := hq X (f.codRestrict S hS y)
    refine Eq.trans (congrArg q (Subtype.ext ?_)) he
    exact hf X y
  have hkill (a : E) (ha : a ∈ generatorRightIdeal Q.ambientNilradical) : g (a * u) = 0 := by
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨Y,hY,c,rfl⟩ := hb
      obtain ⟨y,hy,rfl⟩ := hY
      rw [mul_assoc]
      exact (hg y _).trans (by rw [hnil y hy,LinearMap.zero_apply])
    | zero => simp
    | add b c _ _ hb hc => rw [add_mul,map_add,hb,hc,add_zero]
    | smul b c _ hc => rw [smul_mul_assoc,map_smul,hc,smul_zero]
  have hlev (a : UniversalEnvelopingAlgebra ℂ Q.levi.group.complexLieAlgebra) (x : E) :
      g (LieEnvelopingEquiv.map Q.levi.complexInclusion a * x) =
        lift ℂ (ξ.comp Q.leviToLie) a (g x) := by
    induction a using envInduction generalizing x with
    | algebraMap c =>
      rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
        (lift ℂ (ξ.comp Q.leviToLie)).commutes,Module.algebraMap_end_apply]
    | ι A => rw [LieEnvelopingEquiv.map_generator,lift_ι_apply]; exact hg (Q.leviToLie A) x
    | add a b ha hb => rw [map_add,add_mul,map_add,ha,hb,map_add,LinearMap.add_apply]
    | mul a b ha hb =>
      rw [map_mul (LieEnvelopingEquiv.map Q.levi.complexInclusion) a b,mul_assoc,ha,hb,
        map_mul (lift ℂ (ξ.comp Q.leviToLie)) a b,Module.End.mul_apply]
  have he := hkill _ (hp z)
  rw [sub_mul,map_sub,sub_eq_zero,hlev,hψ,Module.algebraMap_end_apply] at he
  change ψ (p z) = 0 at hzero
  rw [Subalgebra.mem_center_iff.mp z.property u]
  apply hker (f.codRestrict S hS (z.val * u))
  exact he.trans (by rw [hzero,zero_smul])

variable (S T : Submodule ℂ W)
  (τ : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (q : S →ₗ[ℂ] V)

/-- Separation from every nonzero scalar-character Lie subquotient
of a finite-dimensional layer suffices to lower through that layer. -/
def ThetaParabolicCovariantLayerStatement : Prop :=
  ∀ [FiniteDimensional ℂ V],
  (∀ z : R.envelopingCenter, z.val - LieEnvelopingEquiv.map Q.levi.complexInclusion (p z).val ∈
    generatorRightIdeal Q.ambientNilradical) →
  (∀ X (x : S), ∃ h : π X x.val ∈ S, q ⟨π X x.val, h⟩ = τ (Q.projection X) (q x)) →
  (∀ x, q x = 0 → x.val ∈ T) →
  (∀ (U : Submodule ℂ V) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
      [FiniteDimensional ℂ Y] [Nontrivial Y]
      (ξ : Q.levi.group.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ Y) (f : U →ₗ[ℂ] Y)
      (ψ : Q.levi.group.envelopingCenter →ₐ[ℂ] ℂ), Function.Surjective f →
    (∀ X (x : U), ∃ h : τ X x.val ∈ U, f ⟨τ X x.val, h⟩ = ξ X (f x)) →
    HasSpecifiedInfinitesimalCharacter Q.levi.group ξ ψ → χ ≠ ψ.comp p) →
  CovariantLowers Q π χ S T

theorem thetaParabolicCovariantLayer :
    ThetaParabolicCovariantLayerStatement Q π χ p S T τ q := by
  intro _ hp hq hker hsep
  let A (U : Submodule ℂ V) := (U.comap q).map S.subtype
  have mem (U : Submodule ℂ V) (x : W) : x ∈ A U ↔ ∃ h : x ∈ S, q ⟨x, h⟩ ∈ U := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h, rfl⟩
  suffices lower : ∀ U : Submodule ℂ V, (∀ X, ∀ x ∈ U, τ X x ∈ U) →
      CovariantLowers Q π χ (A U) T by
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
    · refine ⟨1, map_one χ, fun f _ hf x => ?_⟩
      obtain ⟨hx, hy⟩ := (mem U _).mp (hf (x * (1 : R.envelopingCenter).val))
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
    refine CovariantLowers.trans (T := A B) ?_ (ih _ hdim B hb rfl)
    let l : A U →ₗ[ℂ] S := (A U).subtype.codRestrict S (fun x => ((mem U _).mp x.property).choose)
    let g : A U →ₗ[ℂ] U := (q.comp l).codRestrict U (fun x => ((mem U _).mp x.property).choose_spec)
    apply covariantScalarLayer Q p (ξ.comp Q.projection) ψ π χ (A U) (A B)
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
        exact congrArg (fun A => ξ A y) (Q.projectionOnLevi X)
      rw [hξ]
      exact hψ

#check ThetaParabolicCovariantLayerStatement

end Langlands.RealReductive.VoganThetaParabolic
