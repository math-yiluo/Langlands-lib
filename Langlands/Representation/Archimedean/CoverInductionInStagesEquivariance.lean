import Langlands.Representation.Archimedean.CoverIwasawa
import Langlands.Representation.Archimedean.CoverRefinedLeviSections

/-! # Equivariance of a map obtained by induction in stages -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)

/-- Every lift of a point in the Levi centralizer normalizes the lifted unipotent group. -/
theorem coverN_le_comap_conj (hp : IsFiniteCentralCover p) {g : E}
    (hg : p g ∈ P.leviSubgroup) :
    P.coverN p ≤ (P.coverN p).comap (MulAut.conj g).toMonoidHom := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨Y, hY, rfl⟩
  change g * R.coverExp p Y * g⁻¹ ∈ P.coverN p
  rw [← R.coverExp_adjoint p hp g Y]
  exact Subgroup.subset_closure ⟨R.adjoint (p g) Y, P.adjoint_mem_nilradical hg hY, rfl⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Left translation of normalized sections by a group element. -/
def inducedSectionLeftTranslate (τ : P.coverM p →* (W →L[ℂ] W))
    (ν : P.ComplexDual) (a : E) :
    P.inducedSmooth p τ ν →ₗ[ℂ] P.inducedSmooth p τ ν where
  toFun F := ⟨fun g => F.val (a⁻¹ * g), by
    obtain ⟨⟨D, hD, hcont, hderiv⟩, hcov⟩ := F.property
    refine ⟨⟨fun w g => D w (a⁻¹ * g), ?_, ?_, ?_⟩, ?_⟩
    · simp [hD]
    · exact fun w => (hcont w).comp (continuous_const.mul continuous_id)
    · intro X w g
      simpa only [mul_assoc] using hderiv X w (a⁻¹ * g)
    · intro g m X n
      simpa only [mul_assoc] using hcov (a⁻¹ * g) m X n⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

variable {P} {S : ParabolicPair R} (h : P.IsMinimalRefinement S)
  (τ : S.coverM p →* (W →L[ℂ] W)) (hp : IsFiniteCentralCover p)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "T" => zeroLeviRefinement h
local notation "q" => subgroupCover p P.zeroLeviSubgroup
local notation "τLevi" => τ.comp (coverMRefinementInclusion p h)

/-- Apply a linear map on Levi sections to each translated restriction. -/
def refinedLeviSectionQuotient {η : (T).ComplexDual} (ν : P.ComplexDual)
    (J : (T).inducedSmooth q τLevi η →ₗ[ℂ] V) :
    S.inducedSmooth p τ (refinementParameter h η ν) →ₗ[ℂ] (E → V) where
  toFun F g := J (restrictRefinedSectionToLevi p h τ hp η ν g F)
  map_add' F F' := funext fun g => by rw [map_add, map_add]; rfl
  map_smul' c F := funext fun g => by rw [map_smul, map_smul]; rfl

/-- If the map on Levi sections intertwines the Levi action, its induced map satisfies
the normalized parabolic transformation law. -/
theorem refinedLeviSectionQuotient_equivariant {η : (T).ComplexDual} {ν : P.ComplexDual}
    (σ : P.coverM p →* (V →L[ℂ] V)) (J : (T).inducedSmooth q τLevi η →ₗ[ℂ] V)
    (hJ : ∀ (l : P.zeroLeviSubgroup.comap p) F,
      J ((T).inducedSectionLeftTranslate q τLevi η l F) = σ (show P.coverM p from l) (J F))
    (F : S.inducedSmooth p τ (refinementParameter h η ν))
    (g : E) (m : P.coverM p) (X : P.splitPart) (n : P.coverN p) :
    refinedLeviSectionQuotient p h τ hp ν J F (g * m * P.coverA p X * n) =
      Complex.exp (-(ν X + (P.rho X : ℂ))) •
        σ m⁻¹ (refinedLeviSectionQuotient p h τ hp ν J F g) := by
  let c := Complex.exp (-(ν X + (P.rho X : ℂ)))
  let mL : P.zeroLeviSubgroup.comap p := m
  have hsection :
      restrictRefinedSectionToLevi p h τ hp η ν (g * m * P.coverA p X * n) F =
        c • (T).inducedSectionLeftTranslate q τLevi η mL⁻¹
          (restrictRefinedSectionToLevi p h τ hp η ν g F) := by
    apply Subtype.ext
    funext l
    change F.val (g * (m : E) * P.coverA p X * (n : E) * (l : E)) =
      c • F.val (g * ((mL⁻¹)⁻¹ * l : P.zeroLeviSubgroup.comap p).val)
    rw [inv_inv, Subgroup.coe_mul, ← mul_assoc]
    have hl : p (l : E) ∈ P.leviSubgroup := l.property.1
    have hcomm := P.commute_coverA_of_project_mem_levi p hp hl X
    have hreorder : g * (m : E) * P.coverA p X * (n : E) * (l : E) =
        g * (m : E) * (l : E) * P.coverA p X * ((l : E)⁻¹ * (n : E) * (l : E)) := by
      calc
        _ = g * (m : E) * (P.coverA p X * (l : E)) * ((l : E)⁻¹ * (n : E) * (l : E)) := by
          group
        _ = _ := by simp only [← hcomm.eq, mul_assoc]
    let n' : S.coverN p := ⟨(l : E)⁻¹ * (n : E) * (l : E), by
      apply P.coverN_le_of_minimalRefinement p h
      have hli : p ((l : E)⁻¹) ∈ P.leviSubgroup := by rw [map_inv]; exact P.leviSubgroup.inv_mem hl
      have hmem := P.coverN_le_comap_conj p hp hli n.property
      simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using hmem⟩
    rw [hreorder, P.coverA_refinement p h X]
    have hF := F.property.2 (g * (m : E) * (l : E)) 1 ⟨X, h.2.1 X.property⟩ n'
    rw [refinementParameter_add_rho_inclusion h η ν X] at hF
    simpa only [Subgroup.coe_one, mul_one, inv_one, map_one, one_apply_eq_self] using hF
  change J (restrictRefinedSectionToLevi p h τ hp η ν (g * m * P.coverA p X * n) F) =
    c • σ m⁻¹ (J (restrictRefinedSectionToLevi p h τ hp η ν g F))
  rw [hsection, map_smul, hJ mL⁻¹]
  rfl

end Langlands.RealReductive.ParabolicPair
