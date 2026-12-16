import Langlands.Algebra.PBWCoinductionIntersection
import Langlands.Representation.Archimedean.EnvelopingInduction
import Mathlib.LinearAlgebra.Finsupp.LSum

/-! # Free Lie modules and restriction to a subalgebra -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieFree
open Langlands.Algebra Langlands.Algebra.UniversalEnveloping UniversalEnvelopingAlgebra
open Langlands.Archimedean.InfinitesimalCharacter
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {Q : Type v} [LieRing Q] [LieAlgebra ℂ Q] (j : Q →ₗ⁅ℂ⁆ L)
  {W : Type w} [AddCommGroup W] [Module ℂ W] {D : Type z} [AddCommGroup D] [Module ℂ D]
  (π : Q →ₗ⁅ℂ⁆ Module.End ℂ W) (δ : Q →ₗ⁅ℂ⁆ Module.End ℂ D) (p : W →ₗ[ℂ] D)
local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- Covariance under left multiplication by the smaller Lie algebra. -/
def Covariant (f : U →ₗ[ℂ] W) : Prop :=
  ∀ (A : Q) u, f (ι ℂ (j A) * u) = π A (f u)

private theorem covariant_iff (f : U →ₗ[ℂ] W) :
    Covariant j π f ↔ f ∈ leftEquivariantMaps j (lift ℂ π) := by
  constructor
  · intro hf a u
    induction a using envInduction generalizing u with
    | algebraMap c =>
      rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
        (lift ℂ π).commutes,Module.algebraMap_end_apply]
    | ι A => rw [LieEnvelopingEquiv.map_generator,lift_ι_apply]; exact hf A u
    | add a b ha hb => rw [map_add,add_mul,map_add,ha,hb,map_add,LinearMap.add_apply]
    | mul a b ha hb => rw [map_mul (LieEnvelopingEquiv.map j) a b,mul_assoc,ha,hb,
        map_mul (lift ℂ π) a b,Module.End.mul_apply]
  · intro hf A u
    have h := hf (ι ℂ A) u
    rw [LieEnvelopingEquiv.map_generator,lift_ι_apply] at h
    exact h


/-- A surjection of coefficients induces a surjection of covariant maps. -/
theorem covariant_lift [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
    (hi : Function.Injective j) (hp : ∀ A x, p (π A x) = δ A (p x)) (hs : Function.Surjective p)
    (f : U →ₗ[ℂ] D) (hf : Covariant j δ f) :
    ∃ g : U →ₗ[ℂ] W, Covariant j π g ∧ p.comp g = f := by
  classical
  obtain ⟨S,hS⟩ := Submodule.exists_isCompl (LinearMap.range j.toLinearMap)
  let b := Module.finBasis ℂ Q
  let a (i : Fin (Module.finrank ℂ S)) := (Module.finBasis ℂ S i).val
  let c := extendedBasis b j hi S hS
  have hc (i) : c (Fin.natAdd (Module.finrank ℂ Q) i) = a i := by
    simp only [c,extendedBasis,Module.Basis.reindex_apply,finSumFinEquiv_symm_apply_natAdd,
      Module.Basis.map_apply,Module.Basis.prod_apply,Sum.elim_inr]
    exact zero_add (a i)
  have hb := extendedBasis_castAdd b j hi S hS
  let F := fun e => f (complementaryPBWMonomial a e)
  choose G hG using fun e => hs (F e)
  obtain ⟨g,hg,_⟩ := pbwLeftCoinduction ℂ Q L W _ _ j b a c hb hc (lift ℂ π) G
  have hcov := (covariant_iff j π g.val).mpr g.property
  have hcomp : Covariant j δ (p.comp g.val) := by
    intro A u
    rw [LinearMap.comp_apply,hcov A u,hp,LinearMap.comp_apply]
  refine ⟨g.val,hcov,?_⟩
  have h := (pbwLeftCoinduction ℂ Q L D _ _ j b a c hb hc (lift ℂ δ) F).unique
    (y₁ := ⟨_,(covariant_iff j δ _).mp hcomp⟩) (y₂ := ⟨f,(covariant_iff j δ _).mp hf⟩)
    (fun e => (congrArg p (hg e)).trans (hG e)) (fun _ => rfl)
  exact congrArg Subtype.val h

variable (L) (I : Type i)

/-- The free left module on a set of generators, with the Lie action induced
by left multiplication in the enveloping algebra. -/
def action : L →ₗ⁅ℂ⁆ Module.End ℂ (I →₀ U) :=
  (Algebra.lsmul ℂ ℂ (I →₀ U) : U →ₐ[ℂ] Module.End ℂ (I →₀ U)).toLieHom.comp (ι ℂ)

variable {L I}

theorem action_single (x : L) (a : I) (y : U) :
    action L I x (Finsupp.single a y) = Finsupp.single a (ι ℂ x * y) :=
  Finsupp.smul_single _ _ _

theorem lsum_intertwines (f : I → U →ₗ[ℂ] W) (hf : ∀ a, Covariant j π (f a))
    (x : Q) (v : I →₀ U) :
    Finsupp.lsum ℂ f (action L I (j x) v) = π x (Finsupp.lsum ℂ f v) := by
  suffices h : (Finsupp.lsum ℂ f).comp (action L I (j x)) = (π x).comp (Finsupp.lsum ℂ f) from
    DFunLike.congr_fun h v
  apply Finsupp.lhom_ext
  intro a u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,action_single,Finsupp.lsum_single,
    Finsupp.lsum_single,hf a x u]

/-- Restriction of the free module along any embedding of finite-dimensional
complex Lie algebras has the projective lifting property. -/
theorem lift_restriction [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
    (hi : Function.Injective j) (hp : ∀ A x, p (π A x) = δ A (p x)) (hs : Function.Surjective p)
    (f : (I →₀ U) →ₗ[ℂ] D) (hf : ∀ A v, f (action L I (j A) v) = δ A (f v)) :
    ∃ g : (I →₀ U) →ₗ[ℂ] W, (∀ A v, g (action L I (j A) v) = π A (g v)) ∧ p.comp g = f := by
  have hc (a : I) : Covariant j δ (f.comp (Finsupp.lsingle a)) := by
    intro A u
    simp only [LinearMap.comp_apply,Finsupp.lsingle_apply,← action_single,hf]
  choose g hg he using fun a => covariant_lift j π δ p hi hp hs _ (hc a)
  refine ⟨Finsupp.lsum ℂ g,lsum_intertwines j π g hg,?_⟩
  apply Finsupp.lhom_ext
  intro a u
  rw [LinearMap.comp_apply,Finsupp.lsum_single]
  exact DFunLike.congr_fun (he a) u

/-- Extension from the generators by the enveloping action. -/
def extend (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (w : I → W) : (I →₀ U) →ₗ[ℂ] W :=
  Finsupp.lsum ℂ fun a => (LinearMap.applyₗ (R := ℂ) (w a)).comp (lift ℂ ρ).toLinearMap

variable (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (w : I → W)

theorem extend_single (a : I) (y : U) : extend ρ w (Finsupp.single a y) = lift ℂ ρ y (w a) := by
  unfold extend
  rw [Finsupp.lsum_single]
  rfl

theorem extend_intertwines (x : L) (v : I →₀ U) :
    extend ρ w (action L I x v) = ρ x (extend ρ w v) := by
  suffices h : (extend ρ w).comp (action L I x) = (ρ x).comp (extend ρ w) from
    DFunLike.congr_fun h v
  apply Finsupp.lhom_ext
  intro a u
  rw [LinearMap.comp_apply,LinearMap.comp_apply,action_single,extend_single,extend_single,
    map_mul,Module.End.mul_apply,lift_ι_apply]

theorem extend_surjective (hw : Function.Surjective w) : Function.Surjective (extend ρ w) := by
  intro v
  obtain ⟨a,rfl⟩ := hw v
  exact ⟨Finsupp.single a 1,by rw [extend_single,map_one,Module.End.one_apply]⟩

end Langlands.RealReductive.VoganLieFree
