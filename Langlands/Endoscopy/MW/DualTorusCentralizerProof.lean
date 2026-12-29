import Langlands.Endoscopy.MW.DualTorusCentralizer
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Torus.CentralizerConnected
import Langlands.GroupScheme.Torus.CentralizerSmooth
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.Stabilization.Elliptic.DualModel.Connected

/-! # Centralizers of tori in a faithful complex dual representation -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.DualModelConstruction

namespace Langlands.Endoscopy.MW
open Parameter Generic Data

universe u
set_option backward.isDefEq.respectTransparency false

namespace DualTorusCentralizer
local notation "𝕊" => Spec (CommRingCat.of ℂ)
local notation "𝕌₀" => Over.mk (𝟙 𝕊)

variable {G Z : GroupScheme 𝕊} {T : CommGroupScheme 𝕊} {n : ℕ}
  [IsAffineHom G.X.hom] (ρ : MatrixRepresentation G (Fin n)) [Mono ρ.hom.hom]
  {i : T.toGrp ⟶ G}

private theorem detect (hi : IsSplitSubtorus i) (x : 𝕌₀ ⟶ G.X) :
    x ∈ (torusCentralizer i).carrier 𝕌₀ ↔
      ρ.rationalMatrix x ∈ Subgroup.centralizer (Set.range (ρ.restrict i).rationalMatrix) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    rintro _ ⟨t, rfl⟩
    have e := (h 𝕌₀ (𝟙 _) t).symm.eq
    rw [Category.id_comp] at e
    rw [MatrixRepresentation.rationalMatrix_restrict, ← map_mul, ← map_mul, e]
  · intro h
    have : Smooth T.X.hom := hi.1.smooth
    have : IsReduced T.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ T.X.hom
    rw [mem_torusCentralizer_base_iff]
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro t
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
    change x * (t ≫ i.hom.hom) * x⁻¹ = t ≫ i.hom.hom
    apply mul_inv_eq_iff_eq_mul.mpr
    apply ρ.rationalMatrix_injective
    rw [map_mul, map_mul]
    have e := h _ ⟨t, rfl⟩
    rw [MatrixRepresentation.rationalMatrix_restrict] at e
    exact e.symm

theorem range_eq (hi : IsSplitSubtorus i) {j : Z ⟶ G}
    (hj : (torusCentralizer i).IsRepresentedBy j) :
    (ρ.restrict j).rationalMatrix.range = ρ.rationalMatrix.range ⊓
      Subgroup.centralizer (Set.range (ρ.restrict i).rationalMatrix) := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    rw [MatrixRepresentation.rationalMatrix_restrict]
    refine ⟨⟨_, rfl⟩, (detect ρ hi _).mp ?_⟩
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have h := (detect ρ hi x).mpr hx
    rw [← hj.2] at h
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp h
    exact ⟨z, MatrixRepresentation.rationalMatrix_restrict ρ j z⟩

theorem connected [Smooth G.X.hom] [ConnectedSpace G.X.left] (hi : IsSplitSubtorus i) :
    IsConnected {g | g ∈ ρ.rationalMatrix.range ∧
      g ∈ Subgroup.centralizer (Set.range (ρ.restrict i).rationalMatrix)} := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨C, j, hj, hs, hr⟩ := torusCentralizer_hasSmoothClosedRepresentative i hi inferInstance
  have : IsClosedImmersion j.hom.hom.left := hj
  have : IsAffine C.X.left := isAffine_of_isAffineHom j.hom.hom.left
  have : ConnectedSpace C.X.left := hi.1.connectedSpace_centralizer i hr
  change _root_.IsConnected ((ρ.rationalMatrix.range ⊓
    Subgroup.centralizer (Set.range (ρ.restrict i).rationalMatrix) : Subgroup (ComplexGL n)) : Set (ComplexGL n))
  rw [← range_eq ρ hi hr]
  exact isConnected_range_rationalMatrix (ρ.restrict j)

variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}

theorem joint_of_connected (M : DualSubgroup L) {A : Set (ComplexGL L.n)}
    (ha : IsConnected A) (ho : 1 ∈ A) (hle : A ⊆ M.model.dual)
    (he : M.model.dual = L.dual ⊓ Subgroup.centralizer A)
    (hw : ∀ x ∈ M.group, x.1 ∈ Subgroup.centralizer A)
    (ht : L.twist ∈ Subgroup.centralizer A) : M.IsJointLevi := by
  have hsub : A ⊆ (M.jointCenter : Set (ComplexGL L.n)) := by
    intro g hg
    refine ⟨⟨⟨hle hg, Subgroup.mem_centralizer_iff.mpr ?_⟩,
      Subgroup.mem_centralizer_iff.mpr ?_⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    · intro y hy
      exact (Subgroup.mem_centralizer_iff.mp (hw (y, 1) hy) g hg).symm
    · rintro _ ⟨x, hx, rfl⟩
      exact (Subgroup.mem_centralizer_iff.mp (hw x hx) g hg).symm
    · exact Subgroup.mem_centralizer_iff.mp ht g hg
  have hs := ha.isPreconnected.subset_connectedComponentIn ho hsub
  unfold DualSubgroup.IsJointLevi
  apply le_antisymm
  · intro g hg
    refine ⟨M.le hg, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro y hy
    have hm : y ∈ M.jointCenter := connectedComponentIn_subset _ 1 hy
    exact (Subgroup.mem_centralizer_iff.mp hm.1.1.2 g hg).symm
  · rw [he]
    exact inf_le_inf le_rfl (Subgroup.centralizer_le hs)

end DualTorusCentralizer

open DualTorusCentralizer

theorem dualTorusCentralizer : DualTorusCentralizerStatement.{u} := by
  intro W _ L G _ _ _ ρ _ hρ T i hi A
  have hcon : IsConnected {g | g ∈ L.dual ∧ g ∈ Subgroup.centralizer A} := by
    rw [← hρ]
    exact connected ρ hi
  refine ⟨hcon, ?_, ?_⟩
  · intro Z j hj
    have he := range_eq ρ hi hj
    rw [hρ] at he
    refine ⟨he, ?_⟩
    intro M hm hw ht
    have : IsAffineHom T.X.hom := hi.1.isAffineHom
    have : IsAffine T.X.left := isAffine_of_isAffineHom T.X.hom
    have : Smooth T.X.hom := hi.1.smooth
    have : ConnectedSpace T.X.left := hi.1.connectedSpace
    have hA : IsConnected A := isConnected_range_rationalMatrix (ρ.restrict i)
    have hle : A ⊆ M.model.dual := by
      rw [← hm, he, ← hρ]
      rintro _ ⟨t, rfl⟩
      refine ⟨⟨_, (MatrixRepresentation.rationalMatrix_restrict ρ i t).symm⟩,
        Subgroup.mem_centralizer_iff.mpr ?_⟩
      rintro _ ⟨v, rfl⟩
      rw [← map_mul, ← map_mul, mul_comm]
    exact joint_of_connected M hA ⟨1, map_one _⟩ hle (hm.symm.trans he) hw ht
  · intro _ a E C hC
    change _root_.IsConnected {g | g ∈ L.dual ∧ g ∈ Subgroup.centralizer (fixedCenterComponent C.group)}
    rw [hC]
    exact hcon

end Langlands.Endoscopy.MW
