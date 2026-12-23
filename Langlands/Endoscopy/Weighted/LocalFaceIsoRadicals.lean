import Langlands.Endoscopy.Weighted.LocalFaceIsoHeights
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.SubgroupFunctor.IntersectionNormalizer
import Langlands.GroupScheme.Dynamic.TripleParabolicIntersection

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalLieFamily

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie LeviDescentActual
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
    {D : BasedDatum} {D' : BasedDatum} {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {ρ' : Γ →* D'.datum.Aut} {S' : Set D'.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    {C' : LocalLevi π ρ' S'} {e' : V ≃ₗ[ℝ] RealCocharacters D'}
    (U : LocalLieFamily C e) (h : C.Integral) (ν : cocharacterLattice C.P.torus)
    (hs : S ⊆ (C.direction ν).zeros) (b : RegularParameter π ρ S)
    (U' : LocalLieFamily C' e') (b' : RegularParameter π ρ' S')

local notation "λ₀" => C.modelVector h ν
local notation "L₀" => C.B.cellLevi (λ₀)
local notation "ι₀" => C.B.cellLeviHom (λ₀)

namespace FaceIso
variable {U h ν hs b U' b'} (T : U.FaceIso h ν hs b U' b')

/-- Inclusion through the face Levi, as a morphism of group schemes. -/
def embedding : C'.G ⟶ C.G := T.iso.inv ≫ (ι₀)

theorem embedding_closed : IsClosedSubgroup T.embedding :=
  IsClosedSubgroup.iso_comp T.iso.symm (C.B.cellLeviHom_closed _)

theorem embedding_rep : (Dynamic.centralizer (C.torusMap ν)).IsRepresentedBy T.embedding := by
  refine ⟨T.embedding_closed.mono_overHom, ?_⟩
  exact (SubgroupFunctor.range_iso_comp T.iso.symm (ι₀)).trans
    ((C.B.isRepresentedBy_cellLeviHom _).2.trans (by rw [C.generic_modelVector]))

theorem map_embedding : rationalPoints.map T.embedding = T.inclusion := by
  ext g
  simp only [embedding, inclusion, MonoidHom.comp_apply, rationalPoints.map_apply,
    Grp.comp_hom_hom, Category.assoc]

/-- The embedded smaller base Levi represents exactly the ambient base Levi. -/
def PreservesLevi : Prop :=
  (SubgroupFunctor.range C.i).IsRepresentedBy (C'.i ≫ T.embedding)

variable {T}

def PreservesLevi.iso (hl : T.PreservesLevi) : C'.M ≅ C.M :=
  SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy hl
    ⟨((C.centralizer_iff _).mpr (C.chart_zeros 0)).1, rfl⟩

theorem PreservesLevi.iso_comp (hl : T.PreservesLevi) :
    hl.iso.hom ≫ C.i = C'.i ≫ T.embedding :=
  SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hl _

/-- Any cocharacter with the specified centralizer gives a chart, including
agreement of its radical with that of the chosen chart vector. -/
theorem chart_of_centralizer (A : LocalLevi π ρ S)
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ A.G)
    (hc : (Dynamic.centralizer ψ).IsRepresentedBy A.i) :
    ∃ a, SubgroupFunctor.range (A.parabolics.chart a).p = Dynamic.parabolic ψ ∧
      A.radical (A.chartVector a) = (Dynamic.unipotent ψ).rationalPoints := by
  let f := hc.liftOfLE ψ (Dynamic.range_le_centralizer ψ)
  have hf : f ≫ A.i = ψ := hc.liftOfLE_comp _ _
  have hz : IsCentral f := by
    apply isCentral_of_range_le_torusCentralizer (B := Gm _) hc.1
    rw [torusCentralizer_gm_eq_dynamicCentralizer, hf, hc.2]
  let P := A.parabolics.chart 0
  have hi : IsClosedSubgroup A.i := P.inclusion ▸ P.levi.isClosedSubgroup.comp P.parabolic.isClosedSubgroup
  let : Smooth A.M.X.hom := A.redM.smooth
  have hm := IsMaximalTorus.of_comp hi A.maximal
  obtain ⟨τ, ht⟩ := hz.exists_factor_of_isMaximalTorus isSplitTorus_gm.isTorus hm
  have he : A.torusMap (Additive.ofMul τ) = ψ := by
    change τ ≫ A.P.inclusion ≫ A.i = _
    rw [← Category.assoc, ht, hf]
  rw [← he] at hc ⊢
  obtain ⟨a, ha⟩ := A.exists_chart _ ((A.centralizer_iff _).mp hc)
  refine ⟨a, ha, ?_⟩
  rw [A.chart_range] at ha
  exact le_antisymm (A.radical_le _ _ ha.ge) (A.radical_le _ _ ha.le)

theorem PreservesLevi.restrict (hl : T.PreservesLevi) (a : C.refinements ν) :
    ∃ a', C'.radical (C'.chartVector a') =
      (C.radical (C.chartVector a.val)).comap T.inclusion := by
  let τ := C.torusMap (C.chartVector a.val)
  have hc : (Dynamic.centralizer τ).IsRepresentedBy C.i :=
    (C.centralizer_iff _).mpr (C.chart_zeros a.val)
  have hz : Dynamic.centralizer τ ≤ Dynamic.centralizer (C.torusMap ν) := by
    rw [← hc.2]
    exact LocalLevi.FaceChart.levi_le hs
  let ψ := T.embedding_rep.liftOfLE τ ((Dynamic.range_le_centralizer τ).trans hz)
  have he : ψ ≫ T.embedding = τ := T.embedding_rep.liftOfLE_comp _ _
  have hm : (Dynamic.centralizer ψ).IsRepresentedBy C'.i := by
    refine ⟨((C'.centralizer_iff _).mpr (C'.chart_zeros 0)).1, ?_⟩
    rw [Dynamic.centralizer_eq_comap_of_isClosedSubgroup _ _ T.embedding_closed, he]
    let : Mono T.embedding.hom.hom := T.embedding_rep.1
    apply SubgroupFunctor.range_eq_comap_of_range_comp_eq_inf
    rw [hl.2, hc.2, T.embedding_rep.2]
    exact SubgroupFunctor.ext fun X => (inf_eq_right.mpr (hz X)).symm
  obtain ⟨a', _, hu⟩ := chart_of_centralizer C' ψ hm
  refine ⟨a', ?_⟩
  rw [hu, Dynamic.unipotent_eq_comap_of_isClosedSubgroup _ _ T.embedding_closed, he,
    ← T.map_embedding]
  rfl

theorem PreservesLevi.extend (hl : T.PreservesLevi) (a' : Fin (C'.parabolics.n + 1)) :
    ∃ a : C.refinements ν, (C.radical (C.chartVector a.val)).comap T.inclusion =
      C'.radical (C'.chartVector a') := by
  let χ := C.torusMap ν
  let ξ := C'.torusMap (C'.chartVector a')
  let τ := ξ ≫ T.embedding
  have hτ : SubgroupFunctor.range τ ≤ Dynamic.centralizer χ :=
    Dynamic.range_comp_le_centralizer χ _ T.embedding_rep ξ
  obtain ⟨N, hN⟩ := Dynamic.exists_dominant_inclusions χ τ hτ
  let ψ := Dynamic.cocharacterCombination χ τ hτ (N : ℤ)
  obtain ⟨hp, _, hz⟩ := hN (N : ℤ) le_rfl ψ
    (fun _ t => Dynamic.comp_cocharacterCombination χ τ hτ (N : ℤ) t)
  have hc : (Dynamic.centralizer ψ).IsRepresentedBy C.i := by
    refine ⟨((C.centralizer_iff _).mpr (C.chart_zeros 0)).1, ?_⟩
    rw [Dynamic.centralizer_combination_eq_inf χ τ hτ _ hz, ← hl.2]
    have hi : ((Dynamic.centralizer τ).comap T.embedding).IsRepresentedBy C'.i := by
      rw [← Dynamic.centralizer_eq_comap_of_isClosedSubgroup ξ _ T.embedding_closed]
      exact (C'.centralizer_iff _).mpr (C'.chart_zeros a')
    exact (T.embedding_rep.comp_comap hi).2
  obtain ⟨a, ha, hu⟩ := chart_of_centralizer C ψ hc
  refine ⟨⟨a, ha.le.trans hp⟩, ?_⟩
  have he : (Dynamic.unipotent ψ).comap T.embedding = Dynamic.unipotent ξ := by
    apply Dynamic.unipotent_comap_eq_of_orbit _ _ _ _ T.embedding_closed
    intro X g
    apply Dynamic.orbit_cocharacterCombination_of_mem_centralizer χ τ hτ
    rw [← T.embedding_rep.2]
    exact ⟨g, rfl⟩
  change (C.radical (C.chartVector a)).comap _ = _
  rw [hu, ← T.map_embedding]
  exact congrArg SubgroupFunctor.rationalPoints he

theorem PreservesLevi.radicals (hl : T.PreservesLevi) : T.Radicals := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    exact hl.restrict a
  · rintro _ ⟨a', rfl⟩
    exact hl.extend a'

end FaceIso
end Langlands.Endoscopy.Weighted.LocalLieFamily
