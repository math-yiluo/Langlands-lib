import Langlands.Representation.RealReductive.VoganLieFree
import Langlands.Representation.RealReductive.VoganCompactAugmentation
import Langlands.Representation.RealReductive.VoganCompactTransferFrame
import Langlands.Algebra.HarishChandra.VermaProjection

/-! # Prescribed first derivatives of a covariant map -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Langlands.Algebra Langlands.Algebra.UniversalEnveloping UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w

namespace VoganLieFree
open private covariant_iff from Langlands.Representation.RealReductive.VoganLieFree
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {Q : Type v} [LieRing Q] [LieAlgebra ℂ Q] {W : Type w} [AddCommGroup W] [Module ℂ W]
  (j : Q →ₗ⁅ℂ⁆ L) (π : Q →ₗ⁅ℂ⁆ Module.End ℂ W)

private theorem complementary_single {r : ℕ} (a : Fin r → L) (i : Fin r) :
    complementaryPBWMonomial a (Pi.single i 1) = ι ℂ (a i) := by
  have h := HarishChandra.mul_ofFn_prod_pow_single (fun k => ι ℂ (a k)) (fun _ => 0) i
    (fun _ _ he => (he rfl).elim)
  simpa [complementaryPBWMonomial,List.ofFn_const] using h.symm

/-- A prescribed value on the Lie generators extends to a left-covariant map
vanishing at the identity if it vanishes on the smaller Lie algebra. -/
theorem covariant_first [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
    (hi : Function.Injective j) (p : L →ₗ[ℂ] W) (hp : ∀ X, p (j X) = 0) :
    ∃ f : UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] W, Covariant j π f ∧ f 1 = 0 ∧
      ∀ X, f (ι ℂ X) = p X := by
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
  let F (e : Fin (Module.finrank ℂ S) → ℕ) := ∑ i, (e i : ℂ) • p (a i)
  obtain ⟨f,hf,_⟩ := pbwLeftCoinduction ℂ Q L W _ _ j b a c hb hc (lift ℂ π) F
  have hcov := (covariant_iff j π f.val).mpr f.property
  have h1 : f.val 1 = 0 := by
    simpa [complementaryPBWMonomial,List.ofFn_const,F] using hf 0
  refine ⟨f.val,hcov,h1,?_⟩
  suffices f.val.comp (ι ℂ : L →ₗ⁅ℂ⁆ _).toLinearMap = p from LinearMap.congr_fun this
  apply c.ext
  intro i
  change f.val (ι ℂ (c i)) = p (c i)
  refine Fin.addCases ?_ ?_ i
  · intro k
    rw [show c (Fin.castAdd _ k) = j (b k) from hb k, hp, ← mul_one (ι ℂ (j (b k))),
      hcov (b k),h1,map_zero]
  · intro k
    rw [hc,← complementary_single a k,hf]
    simp [F,Pi.single_apply,ite_smul]

end VoganLieFree

namespace VoganThetaParabolic
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)
local notation "S" => Q.compactIntermediatePair.kAlgebra.toSubmodule
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

/-- First order data for inserting a tangent vector into a compact exterior term. -/
structure CompactJet where
  proj : R.complexLieAlgebra →ₗ[ℂ] R.kAlgebra
  proj_val : ∀ X : R.kAlgebra, proj X.val = X
  fieldMap : (U) →ₗ[ℂ] (R.kAlgebra ⧸ (S))
  cov : VoganLieFree.Covariant Q.compactLeviMap Q.compactTangentLie fieldMap
  at_one : fieldMap 1 = 0
  first : ∀ X, fieldMap (ι ℂ X) = -(S).mkQ (proj X)

theorem exists_compactJet : Nonempty Q.CompactJet := by
  obtain ⟨p,hp⟩ := R.kAlgebra.incl.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => Subtype.ext h))
  have hi : Function.Injective Q.compactLeviMap := fun _ _ h =>
    Q.compactLieInclusion_injective (Subtype.ext h)
  have h0 (Z) : (-((S).mkQ.comp p)) (Q.compactLeviMap Z) = 0 := by
    change -(S).mkQ (p (R.kAlgebra.incl.toLinearMap (Q.compactLieInclusion Z))) = 0
    rw [show p (R.kAlgebra.incl.toLinearMap (Q.compactLieInclusion Z)) = Q.compactLieInclusion Z from LinearMap.congr_fun hp _]
    exact neg_eq_zero.mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨Z,rfl⟩)
  obtain ⟨f,hf,h1,hX⟩ := VoganLieFree.covariant_first Q.compactLeviMap Q.compactTangentLie
    hi _ h0
  exact ⟨⟨p,LinearMap.congr_fun hp,f,hf,h1,hX⟩⟩

end VoganThetaParabolic
end Langlands.RealReductive
