import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.GroupScheme.Derived.SplitTorusCommutators
import Langlands.GroupScheme.Reductive.SplitIsogenySimpleRootRigidityProof

/-! # Comparing torus maps on central and coroot cocharacters -/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection DiagramCentersProof GroupScheme SplitIsogenySimpleRootRigidity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}

/-- Cocharacters in the equalizer of two group morphisms. -/
def agreeingCocharacters (f g : T.toGrp ⟶ G) : Submodule ℤ (cocharacterLattice T) :=
  cocharactersLandingIn (𝟙 T.toGrp) (homEqualizerSubgroup f g)

variable {f g : T.toGrp ⟶ G}

theorem mem_agreeingCocharacters {y : cocharacterLattice T} :
    y ∈ agreeingCocharacters f g ↔ CommGroupScheme.groupHom y ≫ f = CommGroupScheme.groupHom y ≫ g := by
  rw [← range_le_homEqualizerSubgroup_iff]
  constructor
  · rintro h U _ ⟨z, rfl⟩
    have hz := h U z
    rw [Category.comp_id] at hz
    exact hz
  · intro h U z
    rw [Category.comp_id]
    exact h U ⟨z, rfl⟩

variable [IsSeparated G.X.hom]

theorem mem_agreeingCocharacters_of_multiple {y : cocharacterLattice T} {m : ℕ} (hm : 0 < m)
    (hy : m • y ∈ agreeingCocharacters f g) : y ∈ agreeingCocharacters f g := by
  obtain ⟨E, i, hi, hc⟩ := homEqualizerSubgroup_isClosedRepresentable f g
  rw [agreeingCocharacters, ← hi.2] at hy ⊢
  apply mem_cocharactersLandingIn_of_zsmul_mem _ hc (m := (m : ℤ)) (by omega)
  simpa only [natCast_zsmul] using hy

/-- A pair of maps from a split torus into a separated group agree if they
agree on the central and coroot lattices in a common coordinate system. -/
theorem torus_ext_of_central_coroot (hT : IsSplitTorus T.toGrp) (D : BasedDatum.{0,0,0})
    (e : D.Y ≃ₗ[ℤ] cocharacterLattice T)
    (hc : ∀ y ∈ centralLattice D, CommGroupScheme.groupHom (e y) ≫ f =
      CommGroupScheme.groupHom (e y) ≫ g)
    (hr : ∀ y ∈ corootLattice D, CommGroupScheme.groupHom (e y) ≫ f =
      CommGroupScheme.groupHom (e y) ≫ g) : f = g := by
  suffices top : agreeingCocharacters f g = ⊤ by
    simpa only [Category.id_comp] using (range_le_homEqualizerSubgroup_iff f g (𝟙 T.toGrp)).mp
      (hT.range_le_of_cocharacters _ _ top)
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := e.surjective x
  have := Langlands.Ngo.finite_weylGroup D.datum.flip
  let := Fintype.ofFinite D.datum.flip.weylGroup
  have h₁ := mem_agreeingCocharacters.mpr (hc _ (norm_mem_central D y))
  have h₂ := mem_agreeingCocharacters.mpr (hr _ (sub_norm_mem_coroot D y))
  apply mem_agreeingCocharacters_of_multiple (m := Nat.card D.datum.flip.weylGroup) Nat.card_pos
  rw [map_sub, map_nsmul] at h₂
  simpa only [sub_add_cancel] using (agreeingCocharacters f g).add_mem h₂ h₁

end Langlands.Endoscopy.Weighted
