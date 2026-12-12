import Langlands.Algebra.ProductLieEnveloping
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests

/-! # The infinitesimal character on the product of Harris matrix places -/

noncomputable section

open Langlands.Algebra Langlands.Algebra.ProductLieEnveloping Langlands.Archimedean
open Langlands.Archimedean.Kostant
open scoped Classical

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u a h

variable (n : ℕ) (I : Type u) [DecidableEq I]
  {V : Type a} {V' : Type h}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "L₁" => HarrisUnitaryLieAlgebra n I
local notation "U₁" => UniversalEnvelopingAlgebra ℂ L₁
set_option quotPrecheck false in
local notation "revM" => (Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))).toLieEquiv

private theorem lift_comp_harrisMatrixPlaceLie (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V) (i : I) :
    UniversalEnvelopingAlgebra.lift ℂ (ξ.comp (harrisMatrixPlaceLie n I i)) =
      (UniversalEnvelopingAlgebra.lift ℂ ξ).comp
        (LieEnvelopingEquiv.map (harrisMatrixPlaceLie n I i)) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
    LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- Two actions of the Harris matrix Lie algebra share an infinitesimal
character exactly when their restrictions to all reversed places do. -/
def HarrisMatrixInfinitesimalCharacterPlacewiseStatement [Fintype I]
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V) (ξ' : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V') : Prop :=
  HasCommonInfinitesimalCharacter ξ ξ' ↔
    ∀ i : I, HasCommonInfinitesimalCharacter (ξ.comp (harrisMatrixPlaceLie n I i))
      (ξ'.comp (harrisMatrixPlaceLie n I i))

theorem hasCommonInfinitesimalCharacter_iff_harrisMatrixPlace [Fintype I]
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V) (ξ' : L₁ →ₗ⁅ℂ⁆ Module.End ℂ V') :
    HarrisMatrixInfinitesimalCharacterPlacewiseStatement n I ξ ξ' := by
  refine ⟨hasCommonInfinitesimalCharacter_harrisMatrixPlace n I, ?_⟩
  intro h
  let α := UniversalEnvelopingAlgebra.lift ℂ ξ
  let β := UniversalEnvelopingAlgebra.lift ℂ ξ'
  let s := Algebra.ofId ℂ (Module.End ℂ V × Module.End ℂ V')
  let S : Subalgebra ℂ U₁ := s.range.comap (α.prod β)
  have hS : Subalgebra.center ℂ U₁ ≤ S := by
    refine (pi_center_le (K := ℂ) (I := I) (L := M)).trans (iSup_le ?_)
    intro i
    rintro _ ⟨z, hz, rfl⟩
    let e := LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping (revM))
    let w : VermaGL.center n := e.symm ⟨z, hz⟩
    have hw : LieEnvelopingEquiv.map (revM).toLieHom w.val = z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨z, hz⟩)
    have hsingle : matrixFactorLieInclusion (fun _ : I => n) i =
        lieSingle (K := ℂ) (L := M) i := by
      apply LieHom.ext
      intro X
      funext j
      by_cases hj : j = i
      · subst j
        simp only [matrixFactorLieInclusion_apply, lieSingle_apply, Pi.single_eq_same]
      · simp only [matrixFactorLieInclusion_apply, lieSingle_apply, Pi.single_eq_of_ne hj]
        exact Eq.symm (@Pi.single_eq_of_ne I (fun _ => M) _ (Classical.decEq I) i j hj X)
    have hmap : LieEnvelopingEquiv.map (harrisMatrixPlaceLie n I i) w.val =
        singleEnveloping (K := ℂ) i z := by
      change LieEnvelopingEquiv.map ((matrixFactorLieInclusion (fun _ : I => n) i).comp
        (revM).toLieHom) w.val = _
      rw [hsingle, ← LieEnvelopingEquiv.map_comp, AlgHom.comp_apply, hw]
      rfl
    obtain ⟨c, hc, hc'⟩ := h i w
    rw [lift_comp_harrisMatrixPlaceLie, AlgHom.comp_apply, hmap] at hc hc'
    apply (s.mem_range).mpr
    refine ⟨c, ?_⟩
    change (algebraMap ℂ (Module.End ℂ V) c, algebraMap ℂ (Module.End ℂ V') c) =
      (α (singleEnveloping i z), β (singleEnveloping i z))
    exact Prod.ext (by simpa only [Algebra.algebraMap_eq_smul_one] using hc.symm)
      (by simpa only [Algebra.algebraMap_eq_smul_one] using hc'.symm)
  intro z
  obtain ⟨c, hc⟩ := s.mem_range.mp (hS z.property)
  change (algebraMap ℂ (Module.End ℂ V) c, algebraMap ℂ (Module.End ℂ V') c) =
    (α z.val, β z.val) at hc
  refine ⟨c, ?_, ?_⟩
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact (congrArg Prod.fst hc).symm
  · rw [← Algebra.algebraMap_eq_smul_one]
    exact (congrArg Prod.snd hc).symm

end Langlands.Shimura.KottwitzReal
