import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
import Langlands.Representation.RealReductive.CompactCartanCoverParameter
import Langlands.Representation.RealReductive.CompactCartanCoverModule

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

local notation "F" => formEquiv e
local notation "J" => hp.complexLieEquiv
open Langlands.Algebra Langlands.Archimedean
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The isomorphism taking a central element downstairs to the covering algebra. -/
def inverseCenterEquiv : R.envelopingCenter ≃ₐ[ℂ] S.envelopingCenter :=
  LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping (J).symm)

include hp

theorem lift_center {V : Type w} [AddCommGroup V] [Module ℂ V]
    (d : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (z : R.envelopingCenter) :
    lift ℂ (d.comp (J).symm.toLieHom) z.val = lift ℂ d (hp.inverseCenterEquiv z).val := by
  have he : lift ℂ (d.comp (J).symm.toLieHom) =
      (lift ℂ d).comp (LieEnvelopingEquiv.enveloping (J).symm).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro Y
    change lift ℂ (d.comp (J).symm.toLieHom) (ι ℂ Y) =
      lift ℂ d (LieEnvelopingEquiv.enveloping (J).symm (ι ℂ Y))
    rw [LieEnvelopingEquiv.enveloping_generator, lift_ι_apply, lift_ι_apply]
    rfl
  rw [he]
  rfl

theorem parameter_center_descend (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hr : R.IsRegularParameter 𝔱 lam) {χ : S.envelopingCenter → ℂ}
    (hχ : S.IsInfinitesimalCharacterOfParameter 𝔰
      ((· ∘ₗ S.compactPartInclusion 𝔰) '' S.positiveRootsOfForm 𝔰 (F lam))
      (F lam ∘ₗ S.compactPartInclusion 𝔰) 0 χ) :
    R.IsInfinitesimalCharacterOfParameter 𝔱
      ((· ∘ₗ R.compactPartInclusion 𝔱) '' R.positiveRootsOfForm 𝔱 lam)
      (lam ∘ₗ R.compactPartInclusion 𝔱) 0 (χ ∘ hp.inverseCenterEquiv) := by
  let P := R.positiveRootsOfForm 𝔱 lam
  have hP := (compactCartanCharacterData R 𝔱 ht).2.2.2.1 lam hr
  obtain ⟨_, hell, hpos, -⟩ := R.exists_infinitesimalCharacterOfCompactCartanParameter ht hP lam
  obtain ⟨-, -, V, _, _, d, w, hw, hk, hwt, -, hz⟩ := hχ
  let d' := d.comp (J).symm.toLieHom
  have hd (Y : S.complexLieAlgebra) : d' (J Y) = d Y := by
    change d ((J).symm (J Y)) = _
    rw [LieEquiv.symm_apply_apply]
  let q := R.compactPartInclusion 𝔱
  let r := S.compactPartInclusion 𝔰
  have hq : Function.Surjective q := fun X => ⟨⟨X, X.property, ht.2 X.property⟩, rfl⟩
  have hr' : Function.Surjective r := fun X => ⟨⟨X, X.property, hs.2 X.property⟩, rfl⟩
  refine ⟨hell, hpos, V, _, _, d', w, hw, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨α, ha, rfl⟩ Y hY
    have hy : Y ∈ R.rootSpace 𝔱 α := by
      apply (R.mem_rootSpace _).mpr
      intro X
      obtain ⟨Z, rfl⟩ := hq X
      exact (R.mem_rootSpace _).mp hY Z
    rw [← hp.map_rootSpace] at hy
    obtain ⟨Z, hZ, rfl⟩ := hy
    change d' (J Z) w = 0
    rw [hd]
    apply hk (F α ∘ₗ r) ⟨F α, ?_, rfl⟩ Z
    · exact (S.mem_rootSpace _).mpr fun X => (S.mem_rootSpace _).mp hZ (r X)
    · rw [hp.positiveRootsOfForm_eq ht hs]
      exact Set.mem_image_of_mem _ ha
  · intro X
    obtain ⟨Y, hY⟩ := e.surjective (q X)
    obtain ⟨Z, rfl⟩ := hr' Y
    have hwZ := hwt Z
    have hf : P.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset fun _ h => h.1
    rw [rho_image_comp_of_surjective r hr', hp.positiveRootsOfForm_eq ht hs, rho_image e hf,
      LinearMap.comp_apply, LinearMap.comp_apply, formEquiv_apply, formEquiv_apply, hY] at hwZ
    have he : (X : R.lieAlgebra) = hp.1.lieEquiv R S (Z : S.lieAlgebra) := by
      change (q X : R.lieAlgebra) = hp.1.lieEquiv R S (r Z : S.lieAlgebra)
      rw [hp.lieEquiv_apply, hY]
    rw [rho_image_comp_of_surjective q hq, he, ← hp.complexLieEquiv_tmul, hd]
    exact hwZ
  · intro Y
    have hY := (R.lieSplitComponent_eq_bot_of_isCompactCartan ht).le Y.property
    have he : (Y : R.lieAlgebra) = 0 := (Submodule.mem_bot (R := ℝ)).mp hY
    simp [he]
  · intro z
    rw [show d' = d.comp (J).symm.toLieHom from rfl, hp.lift_center]
    exact hz _

theorem scalar_descend (X : GKModule.{u,v,w} S) {χ : S.envelopingCenter →ₐ[ℂ] ℂ}
    (hχ : ∀ z : S.envelopingCenter, envelopingAction X.lieAction z =
      algebraMap ℂ (Module.End ℂ X.Space) (χ z)) (z : R.envelopingCenter) :
    envelopingAction (hp.descendLie X) z =
      algebraMap ℂ (Module.End ℂ X.Space) (χ (hp.inverseCenterEquiv z)) :=
  (hp.lift_center X.lieAction z).trans (hχ _)

end Langlands.RealReductive.IsCompactCartanCover
