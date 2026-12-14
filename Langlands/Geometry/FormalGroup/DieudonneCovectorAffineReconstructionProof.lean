import Langlands.Geometry.FormalGroup.DieudonneCovectorExtensionTest
import Langlands.Algebra.FullWittCovectorDescent
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Affine reconstruction by primitive Witt covectors over perfect fields -/

noncomputable section

open scoped TensorProduct

universe u

namespace Langlands.DieudonneCovectors

open GroupScheme.AffineCoordinates WittCovector

attribute [local instance] coordinateCharP

section FaithfullyFlat

variable {k A B R : Type u} [Field k] [CommRing A] [CommRing B] [CommRing R]
  [Algebra k A] [Algebra k B] [Algebra k R] [Algebra B R] [IsScalarTower k B R]
  [Module.FaithfullyFlat B R]

private theorem descent (f : A →ₐ[k] R)
    (he : ((Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] R).restrictScalars k).comp f =
      ((Algebra.TensorProduct.includeRight : R →ₐ[B] R ⊗[B] R).restrictScalars k).comp f) :
    ∃ a : A →ₐ[k] B, (IsScalarTower.toAlgHom k B R).comp a = f := by
  let s := IsScalarTower.toAlgHom k B R
  have hi : Function.Injective s :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat B R)).injective
  have h (x : A) : f x ∈ s.range :=
    (Full.tmul_one_eq_one_tmul_iff B R (f x)).mp (DFunLike.congr_fun he x)
  let e := AlgEquiv.ofInjective s hi
  refine ⟨e.symm.toAlgHom.comp (f.codRestrict _ h), AlgHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (f.codRestrict _ h x))

end FaithfullyFlat

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

section Extension

variable (K : Type u) [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
    (T : FinitePGroupScheme p k) (ht : HasAffinePointReconstruction p K (T.baseChange K))

local notation "M" => ofGroupScheme p k (FinitePGroupScheme.G T)
local notation "A" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))

variable {B : Type u} [CommRing B] [Algebra k B] [CharP B p]
  (g : ofGroupScheme p k T.G →ₗ[WittVector p k] Full p B)
  (hf : ∀ x : ofGroupScheme p k T.G, g (frobenius p k (hopfAlgebra T.G.toGrp) x) =
    Full.frobenius (k := k) (g x))
  (hv : ∀ x : ofGroupScheme p k T.G, g (verschiebung p k (hopfAlgebra T.G.toGrp) x) =
    Full.verschiebung (k := k) (g x))

include ht hf hv in
private theorem reconstruct_after_map {R : Type u} [CommRing R] [Algebra k R] [CharP R p]
    (ι : K →ₐ[k] R) (s : B →ₐ[k] R) :
    ∃! a : A →ₐ[k] R, ∀ x : M, Full.map a x.val = Full.map s (g x) := by
  let : Algebra K R := ι.toRingHom.toAlgebra
  let : IsScalarTower k K R := IsScalarTower.of_algHom ι
  refine existsUnique_of_extensionTest p k K T ((Full.map s).comp g) ht ?_ ?_
  · intro x
    rw [LinearMap.comp_apply, hf, Full.map_frobenius, LinearMap.comp_apply]
  · intro x
    rw [LinearMap.comp_apply, hv, Full.map_verschiebung, LinearMap.comp_apply]

include ht in
/-- Affine reconstruction descends along a perfect field extension. -/
theorem hasAffinePointReconstruction_of_baseChange : HasAffinePointReconstruction p k T := by
  intro B _ _ _ g hf hv
  let R := B ⊗[k] K
  have : Nontrivial B := CharP.nontrivial_of_char_ne_one (R := B) (Fact.out : p.Prime).ne_one
  have : Module.FaithfullyFlat B R := inferInstanceAs (Module.FaithfullyFlat B (B ⊗[k] K))
  let s := IsScalarTower.toAlgHom k B R
  have hi : Function.Injective s :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat B R)).injective
  have : Nontrivial R := hi.nontrivial
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  let ι : K →ₐ[k] R := Algebra.TensorProduct.includeRight
  obtain ⟨f,hf',hu⟩ := reconstruct_after_map p k K T ht g hf hv ι s
  let l := (Algebra.TensorProduct.includeLeft : R →ₐ[B] R ⊗[B] R).restrictScalars k
  let r := (Algebra.TensorProduct.includeRight : R →ₐ[B] R ⊗[B] R).restrictScalars k
  have : Nontrivial (R ⊗[B] R) :=
    (Module.FaithfullyFlat.nontrivial_tensorProduct_iff_left B R).mpr inferInstance
  have : CharP (R ⊗[B] R) p := charP_of_injective_algebraMap (algebraMap k (R ⊗[B] R)).injective p
  have hs : l.comp s = r.comp s := AlgHom.ext fun x => DFunLike.congr_fun
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := B) («A» := R) (B := R)) x
  have he : l.comp f = r.comp f := by
    apply (reconstruct_after_map p k K T ht g hf hv (l.comp ι) (l.comp s)).unique
    · intro x
      rw [Full.map_comp, Full.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, hf']
    · intro x
      rw [hs, Full.map_comp, Full.map_comp, LinearMap.comp_apply, LinearMap.comp_apply, hf']
  obtain ⟨a,ha⟩ := descent f he
  change s.comp a = f at ha
  refine ⟨a, fun x => ?_, fun b hb => ?_⟩
  · apply Full.map_injective s hi
    rw [← LinearMap.comp_apply, ← Full.map_comp, ha, hf']
  · have hb' : s.comp b = f := hu _ fun x => by
      rw [Full.map_comp, LinearMap.comp_apply, hb]
    exact AlgHom.ext fun x => hi (DFunLike.congr_fun (hb'.trans ha.symm) x)

end Extension

/-- Primitive covectors reconstruct affine points of every finite commutative
p-group scheme over a perfect field. -/
theorem primitiveAffinePointReconstruction : PrimitiveAffinePointReconstructionStatement p k := by
  intro T
  exact hasAffinePointReconstruction_of_baseChange p k (AlgebraicClosure k) T
    (hasAffinePointReconstruction_of_isAlgClosed p (AlgebraicClosure k) _)

end Langlands.DieudonneCovectors
