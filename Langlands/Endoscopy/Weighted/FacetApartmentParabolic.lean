import Langlands.Endoscopy.Weighted.FacetGeometricWeights
import Langlands.GroupScheme.Dynamic.ActionLieContainment
import Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof

/-! # Face parabolics from cocharacters in the chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "base" => Spec (CommRingCat.of F)
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

namespace Chart

variable {C : Chart R P} {M : Chart S P} {j : M.G ⟶ C.G} {hs : S ⊆ R}
  {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}

/-- Every cocharacter in the apartment factors through each restricted chart.
Test factorization at rational points after lifting the geometric torus points. -/
theorem Restricts.range_cocharacter (hj : C.Restricts M hs j) (h : C.InApartment ν w) :
    SubgroupFunctor.range ν ≤ SubgroupFunctor.range j := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : IsClosedImmersion j.hom.hom.left := hj.closed
  have hp (x : Over.mk (𝟙 base) ⟶ (GmF).toGrp.X) :
      ∃ y : Over.mk (𝟙 base) ⟶ M.G.X, y ≫ j.hom.hom = x ≫ ν.hom.hom := by
    let a : Over.mk (algebraBaseMap F K) ⟶ Over.mk (𝟙 base) :=
      Over.homMk (algebraBaseMap F K) (Category.comp_id _)
    obtain ⟨t, ht, -⟩ := h (a ≫ x)
    obtain ⟨b, hb, -⟩ := hj.torus t
    have he : M.point b ≫ j.hom.hom = a ≫ x ≫ ν.hom.hom := by
      rw [hb, ← ht, Category.assoc]
    have : Subsingleton (Over.mk (𝟙 base)).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum F))
    have : IsReduced (Over.mk (𝟙 base)).left := inferInstanceAs (IsReduced base)
    have hsub : Set.range (x ≫ ν.hom.hom).left ⊆ Set.range j.hom.hom.left := by
      rintro _ ⟨p, rfl⟩
      let z : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
      refine ⟨(M.point b).left z, ?_⟩
      have he' := congrArg (fun f => f.left z) he
      change j.hom.hom.left ((M.point b).left z) = (x ≫ ν.hom.hom).left (a.left z) at he'
      rw [he', show a.left z = p from Subsingleton.elim _ _]
    obtain ⟨l, hl⟩ := FiniteIndexTransfer.exists_lift_of_range_subset
      j.hom.hom.left (x ≫ ν.hom.hom).left hsub
    exact ⟨Over.homMk l (by rw [← Over.w j.hom.hom, ← Category.assoc, hl, Over.w]),
      Over.OverMorphism.ext hl⟩
  obtain ⟨f, hf⟩ := isSplitTorus_gm.exists_factor_of_kpoints j.hom.hom ν.hom.hom hp
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact SubgroupFunctor.mem_range.mpr ⟨y ≫ f, by rw [Category.assoc, hf]⟩

/-- The rational cocharacter of the restricted group in the given apartment. -/
def Restricts.apartmentLift (hj : C.Restricts M hs j) (h : C.InApartment ν w) :
    (GmF).toGrp ⟶ M.G :=
  SubgroupFunctor.IsRepresentedBy.factorHom
    (show (SubgroupFunctor.range j).IsRepresentedBy j from ⟨hj.closed.mono_overHom, rfl⟩)
    ν (hj.range_cocharacter h)

theorem Restricts.apartmentLift_comp (hj : C.Restricts M hs j) (h : C.InApartment ν w) :
    hj.apartmentLift h ≫ j = ν :=
  SubgroupFunctor.IsRepresentedBy.factorHom_comp
    (show (SubgroupFunctor.range j).IsRepresentedBy j from ⟨hj.closed.mono_overHom, rfl⟩)
    ν (hj.range_cocharacter h)

theorem Restricts.inApartment_lift (hj : C.Restricts M hs j) (h : C.InApartment ν w) :
    M.InApartment (hj.apartmentLift h) w := by
  have : Mono j.hom.hom := hj.closed.mono_overHom
  intro a
  obtain ⟨t, ht, ht'⟩ := h a
  obtain ⟨b, hb, hb'⟩ := hj.torus t
  refine ⟨b, ?_, fun χ => (hb' χ).trans (ht' χ)⟩
  apply (cancel_mono j.hom.hom).mp
  rw [Category.assoc, ← Grp.comp_hom_hom, hj.apartmentLift_comp h, ht, hb]

/-- Vanishing on every root gives the full centralizer. -/
theorem InApartment.centralizer_eq_top (h : C.InApartment ν w)
    (hzero : ∀ a : R, w (D.datum.root a) = 0) :
    Dynamic.centralizer ν = ⊤ := by
  have : ConnectedSpace C.G.X.left := C.redG.connectedSpace
  rw [← AutomorphicAction.cocharacterAction_centralizer]
  apply AutomorphicAction.centralizer_eq_top_of_lieKernel
  intro X
  rw [AutomorphicAction.cocharacterAction_centralizer, (dynamicLie F C.G ν X).1]
  have htop : (⊤ : Submodule F (RationalLie.Space C.G)) ≤
      weightSpace ν (Gm.powerHom base 0) := by
    rw [← Lie.iSup_weightSpace_powerHom_eq_top ν]
    refine iSup_le fun n Y hY => ?_
    by_cases hn : n = 0
    · exact hn ▸ hY
    obtain ⟨ht, hz⟩ := h.weight_support hY
    have hy : Y = 0 := by
      apply Lie.lieKernelMapLinear_base_injective F K C.G
      apply C.expand.symm.injective
      rw [map_zero, map_zero]
      exact Prod.ext (ht hn) (funext fun a => hz a (by rw [hzero a]; exact Ne.symm hn))
    rw [hy]
    exact Submodule.zero_mem _
  exact htop Submodule.mem_top

/-- A restricted subgroup on whose roots the weights vanish centralizes
the cocharacter on all test schemes. -/
theorem Restricts.le_centralizer (hj : C.Restricts M hs j) (h : C.InApartment ν w)
    (hzero : ∀ a : S, w (D.datum.root a) = 0) :
    SubgroupFunctor.range j ≤ Dynamic.centralizer ν := by
  have ht := (hj.inApartment_lift h).centralizer_eq_top hzero
  rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup _ _ hj.closed,
    hj.apartmentLift_comp h] at ht
  intro U x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ∈ ((Dynamic.centralizer ν).comap j).carrier U := by
    rw [ht]
    exact Subgroup.mem_top _
  exact hy

end Chart

namespace Inherited

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {t : Transport R k}
  {v₀ : ToralPoint D ℚ} {W : Words I} {Y : Inherited t S W v₀ e P}
  {ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ Y.C.G} {w : D.X →ₗ[ℤ] ℤ}

/-- A rational apartment cocharacter that vanishes on the original Levi's
roots yields a face parabolic with the indicated signs. -/
theorem RootParabolic.exists_of_inApartment (h : Y.C.InApartment ν w)
    (hst : S ⊆ T) (ht : T ⊆ R) (hq : q ⊆ R)
    (hT : ∀ a : R, a.val ∈ T ↔ w (D.datum.root a) = 0)
    (hQ : ∀ a : R, a.val ∈ q ↔ 0 ≤ w (D.datum.root a)) :
    ∃ X : Y.RootParabolic T q, SubgroupFunctor.range X.p = Dynamic.parabolic ν ∧
      SubgroupFunctor.range (X.l ≫ X.p) = Dynamic.centralizer ν := by
  refine RootParabolic.exists_of_dynamic ν hst ht hq (Y.levi.le_centralizer h ?_) ?_ ?_
  · intro a
    exact (hT ⟨a, Y.sub a.property⟩).mp (hst a.property)
  · intro X z
    rw [h.mem_centralizer_iff]
    simp_rw [hT]
  · intro X z
    rw [h.mem_parabolic_iff]
    simp_rw [hQ, not_le]

end Inherited
end Langlands.Endoscopy.Weighted.Facet
