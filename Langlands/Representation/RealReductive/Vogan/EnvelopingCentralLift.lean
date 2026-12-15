import Langlands.Algebra.PBWCoinductionIntersection
import Langlands.Representation.RealReductive.Bridge.HarishChandraTransport
import Langlands.Representation.Archimedean.EnvelopingInduction

/-! # Lifting Lie intertwiners through a quotient separated by the center -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.RealReductive
open Langlands.Algebra Langlands.Algebra.UniversalEnveloping UniversalEnvelopingAlgebra
open Langlands.Archimedean.InfinitesimalCharacter
attribute [local instance 100] LieRing.ofAssociativeRing

namespace EnvelopingCentralLift
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] (Q : LieSubalgebra ℂ L)
  {W D V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup V] [Module ℂ V]
  (π : Q →ₗ⁅ℂ⁆ Module.End ℂ W) (δ : Q →ₗ⁅ℂ⁆ Module.End ℂ D)
  (p : W →ₗ[ℂ] D) (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ V)
local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- Covariance under left multiplication by the smaller Lie algebra. -/
def Covariant (f : U →ₗ[ℂ] W) : Prop :=
  ∀ (A : Q) u, f (ι ℂ (A : L) * u) = π A (f u)

private theorem covariant_iff (f : U →ₗ[ℂ] W) :
    Covariant Q π f ↔ f ∈ leftEquivariantMaps Q.incl (lift ℂ π) := by
  constructor
  · intro hf a u
    induction a using envInduction generalizing u with
    | algebraMap c =>
      rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,
        (lift ℂ π).commutes,Module.algebraMap_end_apply]
    | ι A => rw [LieEnvelopingEquiv.map_generator,lift_ι_apply]; exact hf A u
    | add a b ha hb => rw [map_add,add_mul,map_add,ha,hb,map_add,LinearMap.add_apply]
    | mul a b ha hb => rw [map_mul (LieEnvelopingEquiv.map Q.incl) a b,mul_assoc,ha,hb,
        map_mul (lift ℂ π) a b,Module.End.mul_apply]
  · intro hf A u
    have h := hf (ι ℂ A) u
    rw [LieEnvelopingEquiv.map_generator,lift_ι_apply] at h
    exact h


/-- A surjection of coefficients induces a surjection of covariant maps. -/
theorem covariant_lift [FiniteDimensional ℂ L] (hp : ∀ A x, p (π A x) = δ A (p x)) (hs : Function.Surjective p)
    (f : U →ₗ[ℂ] D) (hf : Covariant Q δ f) :
    ∃ g : U →ₗ[ℂ] W, Covariant Q π g ∧ p.comp g = f := by
  classical
  obtain ⟨S,hS⟩ := Submodule.exists_isCompl (LinearMap.range Q.incl.toLinearMap)
  let b := Module.finBasis ℂ Q
  let a (i : Fin (Module.finrank ℂ S)) := (Module.finBasis ℂ S i).val
  have hi : Function.Injective Q.incl := Subtype.val_injective
  let c := extendedBasis b Q.incl hi S hS
  have hc (i) : c (Fin.natAdd (Module.finrank ℂ Q) i) = a i := by
    simp only [c,extendedBasis,Module.Basis.reindex_apply,finSumFinEquiv_symm_apply_natAdd,
      Module.Basis.map_apply,Module.Basis.prod_apply,Sum.elim_inr]
    exact zero_add (a i)
  have hb := extendedBasis_castAdd b Q.incl hi S hS
  let F := fun e => f (complementaryPBWMonomial a e)
  choose G hG using fun e => hs (F e)
  obtain ⟨g,hg,_⟩ := pbwLeftCoinduction ℂ Q L W _ _ Q.incl b a c hb hc (lift ℂ π) G
  have hcov := (covariant_iff Q π g.val).mpr g.property
  have hcomp : Covariant Q δ (p.comp g.val) := by
    intro A u
    rw [LinearMap.comp_apply,hcov A u,hp,LinearMap.comp_apply]
  refine ⟨g.val,hcov,?_⟩
  have h := (pbwLeftCoinduction ℂ Q L D _ _ Q.incl b a c hb hc (lift ℂ δ) F).unique
    (y₁ := ⟨_,(covariant_iff Q δ _).mp hcomp⟩) (y₂ := ⟨f,(covariant_iff Q δ _).mp hf⟩)
    (fun e => (congrArg p (hg e)).trans (hG e)) (fun _ => rfl)
  exact congrArg Subtype.val h

private def matrixCoefficient (f : V →ₗ[ℂ] W) (x : V) : U →ₗ[ℂ] W :=
  f.comp ((LinearMap.applyₗ (R := ℂ) x).comp (lift ℂ ρ).toLinearMap)

private theorem matrixCovariant (f : V →ₗ[ℂ] W) (hf : ∀ A : Q, ∀ x, f (ρ A.val x) = π A (f x))
    (x : V) : Covariant Q π (matrixCoefficient ρ f x) := by
  intro A u
  change f (lift ℂ ρ (ι ℂ A.val * u) x) = π A (f (lift ℂ ρ u x))
  rw [map_mul,Module.End.mul_apply,lift_ι_apply,hf A]

/-- If the central element acts as the identity on the source and kills
all kernel-valued covariant maps at evaluation, each map lifts uniquely. -/
def Statement [FiniteDimensional ℂ L] (z : U) : Prop :=
  (∀ u, u * z = z * u) → lift ℂ ρ z = 1 →
  (∀ A x, p (π A x) = δ A (p x)) → Function.Surjective p →
  (∀ f : U →ₗ[ℂ] W, Covariant Q π f → p.comp f = 0 → f z = 0) →
  ∀ f : V →ₗ[ℂ] D, (∀ A : Q, ∀ x, f (ρ A.val x) = δ A (f x)) →
    ∃! g : V →ₗ[ℂ] W, (∀ A : Q, ∀ x, g (ρ A.val x) = π A (g x)) ∧ p.comp g = f

theorem centralLift [FiniteDimensional ℂ L] (z : U) : Statement Q π δ p ρ z := by
  intro hz hρ hp hs hk f hf
  choose F hF hP using fun x => covariant_lift Q π δ p hp hs _ (matrixCovariant Q δ ρ f hf x)
  have det (x : V) (g : U →ₗ[ℂ] W) (hg : Covariant Q π g)
      (h : ∀ u, p (g u) = f (lift ℂ ρ u x)) : g z = F x z := by
    apply sub_eq_zero.mp
    refine hk (g - F x) ?_ ?_
    · intro A u
      rw [LinearMap.sub_apply,hg A u,hF x A u,LinearMap.sub_apply,map_sub]
    · ext u
      rw [LinearMap.comp_apply,LinearMap.sub_apply,map_sub,h]
      exact sub_eq_zero.mpr (LinearMap.congr_fun (hP x) u).symm
  have hP' (x : V) (u : U) : p (F x u) = f (lift ℂ ρ u x) := LinearMap.congr_fun (hP x) u
  let g : V →ₗ[ℂ] W := {
    toFun x := F x z
    map_add' := by
      intro x y
      refine (det _ (F x + F y) ?_ ?_).symm
      · intro A u
        rw [LinearMap.add_apply,hF x A u,hF y A u,LinearMap.add_apply,map_add]
      · intro u
        rw [LinearMap.add_apply,map_add,hP',hP',map_add,map_add]
    map_smul' := by
      intro a x
      refine (det _ (a • F x) ?_ ?_).symm
      · intro A u
        rw [LinearMap.smul_apply,hF x A u,LinearMap.smul_apply,map_smul]
      · intro u
        rw [LinearMap.smul_apply,map_smul,hP',map_smul,map_smul] }
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro A x
    let t := (F x).comp (LinearMap.mulRight ℂ (ι ℂ A.val))
    have ht : Covariant Q π t := by
      intro B u
      simp only [t,LinearMap.comp_apply,LinearMap.mulRight_apply,mul_assoc,hF x B]
    have he := det (ρ A.val x) t ht fun u => by
      rw [show t u = F x (u * ι ℂ A.val) from rfl,hP',map_mul,Module.End.mul_apply,lift_ι_apply]
    change F (ρ A.val x) z = π A (F x z)
    rw [← he,show t z = F x (z * ι ℂ A.val) from rfl,← hz,hF x A]
  · ext x
    change p (F x z) = f x
    rw [hP',hρ,Module.End.one_apply]
  · rintro t ⟨ht,he⟩
    ext x
    have h := det x _ (matrixCovariant Q π ρ t ht x) fun u => LinearMap.congr_fun he _
    change t (lift ℂ ρ z x) = F x z at h
    rw [hρ,Module.End.one_apply] at h
    exact h

#check Statement
end EnvelopingCentralLift
end Langlands.RealReductive
