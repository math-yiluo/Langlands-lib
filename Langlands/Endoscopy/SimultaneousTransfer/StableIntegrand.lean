import Langlands.Endoscopy.SimultaneousTransfer.StableCompact
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryProjectionBasic
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryOrbit
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.TraceFormula.TwistedSupportCompact

/-! # Local constancy of the integrand on a slice -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme QuotientIntegration
open scoped PointInstances
namespace RegularSlice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {J H : GroupScheme (Spec (CommRingCat.of F))}
  {φ : J ≅ J} {θ : H ≅ H} {E : Auxiliary θ φ} {p q : Regular φ}

private theorem project_mem (P : E.Projection p) (x : rationalPoints J)
    (hx : x ∈ (rationalTwist φ).centralizer p.val) : E.project x ∈ neutralPoints P.i := by
  obtain ⟨m⟩ := p.property
  have : ConnectedSpace m.Z.X.left :=
    (StableRepresentatives.full_torus E.upstairs.isConnectedReductive E.innerUp m).connectedSpace
  have hfix : m.i ≫ (adjointAt φ p.val).hom = m.i :=
    (range_le_endomorphismFixedSubgroup_iff _ m.i).mp m.represents.2.le
  have hle : SubgroupFunctor.range (m.i ≫ E.π) ≤
      endomorphismFixedSubgroup (adjointAt θ (E.project p.val)).hom := by
    rw [range_le_endomorphismFixedSubgroup_iff, Category.assoc, ← E.adjointAt_hom_comp_π,
      ← Category.assoc, hfix]
  let ρ := SubgroupFunctor.IsRepresentedBy.liftOfLE P.represents (m.i ≫ E.π) hle
  have hρ : ρ ≫ P.i = m.i ≫ E.π := SubgroupFunctor.IsRepresentedBy.liftOfLE_comp P.represents _ _
  rw [← (schemeCentralizer J φ p.val m.Z m.i m.represents).1] at hx
  obtain ⟨z, rfl⟩ := hx
  refine ⟨rationalPoints.map (IdentityComponent.factor P.Z ρ) z, ?_⟩
  change (z ≫ (IdentityComponent.factor P.Z ρ).hom.hom) ≫ (identityComponentι P.Z ≫ P.i).hom.hom =
    (z ≫ m.i.hom.hom) ≫ E.π.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, IdentityComponent.factor_identityComponentι_assoc,
    hρ, Grp.comp_hom_hom, Category.assoc]

/-- The neutral subgroups in the projected orbital integrals agree throughout the slice. -/
theorem Same.neutral (h : Same p q) (P : E.Projection p) (Q : E.Projection q)
    [TopologicalSpace F] [IsAffine J.X.left] [IsAffine H.X.left] (A : E.Action) :
    neutralPoints P.i = neutralPoints Q.i := by
  have : IsAffineHom J.X.hom := E.upstairs.isConnectedReductive.isAffineHom
  ext y
  obtain ⟨x, rfl⟩ := A.surjective y
  constructor
  · intro hx
    apply project_mem Q
    rw [← h.rational]
    exact P.fixes x hx
  · intro hx
    apply project_mem P
    rw [h.rational]
    exact Q.fixes x hx

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

private theorem uniform_on_compact (S : Stable E) (f : E.testSpace S.χ) (p : Regular φ)
    {L : Set (rationalPoints H)} (hL : IsCompact L) :
    ∀ᶠ y in 𝓝 p.val, ∀ x ∈ L, f.val (S.action.act x y) = f.val (S.action.act x p.val) := by
  have ho : IsOpen {z : rationalPoints H × rationalPoints J |
      f.val (S.action.act z.1 z.2) = f.val (S.action.act z.1 p.val)} := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hf := (IsLocallyConstant.iff_eventually_eq _).mp f.property.1
    have ha := (S.action.continuous p.val).comp (continuous_fst (Y := rationalPoints J))
    filter_upwards [S.action.continuous_act₂.continuousAt.eventually (hf (S.action.act z.1 z.2)),
      ha.continuousAt.eventually (hf (S.action.act z.1 p.val))] with y h1 h2
    exact h1.trans (hz.trans h2.symm)
  obtain ⟨U, V, _, hv, hlu, hpv, h⟩ := generalized_tube_lemma hL
    (isCompact_singleton (x := p.val)) ho (by rintro ⟨x, y⟩ ⟨_, hy⟩; change y = p.val at hy; rw [hy]; exact rfl)
  filter_upwards [hv.mem_nhds (hpv rfl)] with y hy
  exact fun x hx => h (show (x, y) ∈ U ×ˢ V from ⟨hlu hx, hy⟩)

/-- Uniform equality on the entire acting group, using properness at the center only. -/
theorem integrand_near [CharZero F] [IsAffineHom H.X.hom] (S : Stable E) (f : E.testSpace S.χ)
    (p : Regular φ) : ∀ᶠ y in 𝓝 p.val, ∀ q : Regular φ, q.val = y → Same p q →
      ∀ x, f.val (S.action.act x q.val) = f.val (S.action.act x p.val) := by
  obtain ⟨C, hc, hsupp⟩ := f.property.2.2
  obtain ⟨D, hd, hnear⟩ := compact_orbit E p hc
  let Z := neutralPoints (S.projection p).i
  let O := cosetOrbit (rationalTwist θ) (E.project p.val) (S.projection p).le
  have hO : IsProperMap O := semisimpleOrbitProper H E.downstairs.isConnectedReductive θ
    E.innerDown.finiteGeometricOuterOrder _ (S.projection p).toSemisimpleModel (S.projection p).le
  have he := leftQuotient_isOpenQuotientMap Z
  obtain ⟨L, hl, hcov⟩ := TraceFormula.exists_isCompact_subset_image_of_isOpenMap he.isOpenMap
    he.surjective (hO.isCompact_preimage (hc.union hd))
  filter_upwards [hnear, uniform_on_compact S f p hl] with y hy hL
  rintro q rfl h x
  by_cases hx : O (leftQuotientMap Z x) ∈ C ∪ D
  · obtain ⟨a, ha, heq⟩ := hcov hx
    have ep := congrArg (E.orbit S.action p (S.projection p)) heq
    have eq : leftQuotientMap (neutralPoints (S.projection q).i) a =
        leftQuotientMap (neutralPoints (S.projection q).i) x := by
      rw [← h.neutral (S.projection p) (S.projection q) S.action]
      exact heq
    have eq' := congrArg (E.orbit S.action q (S.projection q)) eq
    change S.action.act a p.val = S.action.act x p.val at ep
    change S.action.act a q.val = S.action.act x q.val at eq'
    rw [← ep, ← eq']
    exact hL a ha
  · obtain ⟨g, rfl⟩ := S.action.surjective x
    have horb : O (leftQuotientMap Z (E.project g)) = E.project ((rationalTwist φ).conj g p.val) := by
      rw [← S.action.lifted, S.action.projects]
      rfl
    rw [horb] at hx
    rw [S.action.lifted, S.action.lifted]
    have hz : f.val ((rationalTwist φ).conj g q.val) = 0 :=
      Classical.byContradiction fun hn => hx (Or.inr (hy h g (hsupp _ hn)))
    exact hz.trans (Classical.byContradiction fun hn => hx (Or.inl (hsupp _ hn))).symm

end RegularSlice
end Langlands.Endoscopy.SimultaneousTransfer
