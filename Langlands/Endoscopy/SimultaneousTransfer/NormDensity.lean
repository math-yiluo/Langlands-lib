import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.SimultaneousTransfer.ChartCriterion
import Langlands.Endoscopy.SimultaneousTransfer.RegularSlice
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicTest

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped PointInstances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G H K J V : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}

namespace LeviPerturbation
open private genericRegular uncountableParameters from
  Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation
open private chooseParameter from Langlands.Endoscopy.SimultaneousTransfer.StableSeparation

variable [IsAffine J.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType V.X.hom]

/-- Central perturbations can be made inside any prescribed open set. -/
theorem dense_common (L : LeviCoordinates φ ψ) : Dense L.regular := by
  rw [dense_iff_inter_open]
  intro W ho hne
  obtain ⟨p, hp⟩ := hne
  obtain ⟨U, hu, rfl⟩ := (show Topology.IsInducing (Subtype.val : Regular ψ → rationalPoints V)
    from ⟨rfl⟩).isOpen_iff.mp ho
  obtain ⟨coch, hc, hg⟩ := genericRegular L p
  have hv : ∀ᶠ z in 𝓝 (1 : rationalPoints V), z * p.val ∈ U :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds
      (hu.mem_nhds (by simpa using (show p.val ∈ U from hp)))
  obtain ⟨t, ht, hU⟩ := chooseParameter uncountableParameters (rationalPoints.map coch) hg hv
  exact ⟨_, hU, ht⟩

end LeviPerturbation

namespace LeviCoordinates
variable [IsAffine H.X.left] [IsAffine K.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]
  (L : LeviCoordinates θ σ)

omit [CharZero F] in
/-- Near a common regular point every nearby ambient class meets the
prescribed open neighborhood in the Levi. -/
theorem near_image (inner : GeometricallyInner θ) (p : L.regular)
    {U : Set (rationalPoints K)} (ho : IsOpen U) (hp : p.val.val ∈ U) :
    ∀ᶠ y in 𝓝 (L.ambient p).val, ∃ q ∈ U, ∃ g,
      (rationalTwist θ).conj g (L.chart.j q) = y := by
  obtain ⟨W, hw, he⟩ := L.chart.product.isEmbedding.isInducing.isOpen_iff.mp
    (ho.preimage (continuous_fst (Y := ↥L.chart.U)))
  have hj (q : rationalPoints K) : L.chart.j q ∈ W ↔ q ∈ U := by
    have eq := Set.ext_iff.mp he (q, 1)
    change ((rationalTwist θ).right (L.chart.j q) 1 ∈ W ↔ q ∈ U) at eq
    rwa [TwistedSpace.right_one] at eq
  filter_upwards [RegularSlice.near L.reductive inner (L.ambient p)
    (hw.mem_nhds ((hj _).mpr hp))] with y hy
  obtain ⟨x, hx, hz, g, hg⟩ := hy
  rw [← L.centralizer_map_eq p] at hz
  obtain ⟨m, _, hm⟩ := hz
  have heq : L.chart.j (m * p.val.val) = x := by
    change L.chart.i m = x * (L.chart.j p.val.val)⁻¹ at hm
    rw [L.origin, map_mul, mul_assoc, ← L.origin, hm, inv_mul_cancel_right]
  exact ⟨m * p.val.val, (hj _).mp (heq.symm ▸ hx), g, by rw [heq, hg]⟩

/-- Pull a dense invariant open locus back to the Levi. -/
theorem dense_pull (inner : GeometricallyInner θ) (levi : IsConnectedReductive K)
    (small : GeometricallyInner σ) {S : Set (rationalPoints H)} (hs : Dense (interior S))
    (stable : ∀ g x, (rationalTwist θ).conj g x ∈ S → x ∈ S) :
    Dense (L.chart.j ⁻¹' interior S) := by
  rw [dense_iff_inter_open]
  intro U ho hn
  have hr := TransitionDensity.dense_regular levi small
  obtain ⟨q, hq, hreg⟩ := dense_iff_inter_open.mp hr U ho hn
  obtain ⟨x, hx, ha⟩ := dense_iff_inter_open.mp (LeviPerturbation.dense_common L)
    (Subtype.val ⁻¹' U) (ho.preimage continuous_subtype_val)
    ⟨⟨q, show q ∈ {p | Nonempty (RegularModel σ p)} from interior_subset hreg⟩, hq⟩
  obtain ⟨y, hy, z, hz, g, rfl⟩ := ((mem_closure_iff_frequently.mp (hs _)).and_eventually
    (L.near_image inner ⟨x, ha⟩ ho hx)).exists
  have hc : Continuous ((rationalTwist θ).conj g) := by
    change Continuous fun t : rationalPoints H => g⁻¹ * t * rationalPoints.map θ.hom g
    exact (continuous_const.mul continuous_id).mul continuous_const
  exact ⟨z, hz, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hy)) fun t ht => stable g t ht)⟩

end LeviCoordinates

namespace NormData
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (N : NormData α θ)

/-- The strong norm locus downstairs, prior to auxiliary lifting. -/
def strongLocus : Set (rationalPoints H) := {x | N.Strong x}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem strong_conj (g x : rationalPoints H)
    (hx : (rationalTwist θ).conj g x ∈ N.strongLocus) : x ∈ N.strongLocus := by
  obtain ⟨p, ⟨t, a, b, ha, hb⟩, hp⟩ := hx
  let g' := rationalExtend F (AlgebraicClosure F) H g
  refine ⟨p, ⟨t, a, b * g'⁻¹, ha, ?_⟩, hp⟩
  have he := StableRepresentatives.conj_ext θ g x
  simp only [rationalExtend_eq_baseChangeBasePoint] at he
  rw [TwistedSpace.conj_mul, hb, he, ← TwistedSpace.conj_mul]
  simp only [g', rationalExtend_eq_baseChangeBasePoint, mul_inv_cancel, ParabolicChart.conj_one]

end NormData

/-- Density of the interior of the strong norm locus on the endoscopic
space itself. This involves neither the auxiliary extension nor the Levi. -/
def NormDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] (α : G ≅ G) (θ : H ≅ H) (N : NormData α θ),
    IsConnectedReductive G → FiniteGeometricOuterOrder α → IsQuasiSplit H →
      GeometricallyInner θ → Dense (interior N.strongLocus)

namespace NormData
variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom K.X.hom]
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
  {E : Auxiliary θ φ} {B : Auxiliary σ ψ} {N : NormData α θ}

omit [CharZero F] [LocallyOfFiniteType J.X.hom] in
private theorem dense_on_regular {U : Set (rationalPoints J)} (ho : IsOpen U) (hd : Dense U)
    (red : IsConnectedReductive J) (inner : GeometricallyInner φ) :
    Dense ((Subtype.val : Regular φ → rationalPoints J) ⁻¹' U) := by
  have hi : Topology.IsInducing (Subtype.val : Regular φ → rationalPoints J) := ⟨rfl⟩
  apply hi.dense_iff.mpr
  intro p
  refine closure_mono ?_ ((hd.inter_of_isOpen_left (TransitionDensity.dense_regular red inner) ho)
    p.val)
  rintro x ⟨hx, hx'⟩
  exact ⟨⟨x, show x ∈ {p | Nonempty (RegularModel φ p)} from interior_subset hx'⟩, hx, rfl⟩

omit [CharZero F] in
/-- Auxiliary strong rows contain a dense open set. -/
theorem rows_dense (E : Auxiliary θ φ) (hd : Dense (interior N.strongLocus)) :
    Dense (interior (N.rows E)) := by
  have : Smooth H.X.hom := E.downstairs.isConnectedReductive.smooth
  have ho : IsOpen (E.project ⁻¹' interior N.strongLocus) :=
    isOpen_interior.preimage E.continuous_project
  refine Dense.mono (interior_maximal ?_ (ho.preimage continuous_subtype_val))
    (dense_on_regular ho (hd.preimage E.isOpenMap_project) E.upstairs.isConnectedReductive E.innerUp)
  intro x hx
  exact show E.project x.val ∈ N.strongLocus from interior_subset hx

omit [IsAffineHom K.X.hom] in
/-- Ambient rows are dense without a norm chart on a smaller source group. -/
theorem ambient_dense (W : AuxiliaryLevi E B) (hd : Dense (interior N.strongLocus)) :
    Dense (W.ambientRows N) := by
  have : Smooth K.X.hom := B.downstairs.isConnectedReductive.smooth
  have h := W.down.dense_pull E.innerDown B.downstairs.isConnectedReductive B.innerDown
    hd N.strong_conj
  have ho : IsOpen (B.project ⁻¹' (W.down.chart.j ⁻¹' interior N.strongLocus)) :=
    (isOpen_interior.preimage W.down.chart.continuous_j).preimage B.continuous_project
  have hv := dense_on_regular ho (h.preimage B.isOpenMap_project) B.upstairs.isConnectedReductive
    B.innerUp
  refine Dense.mono ?_ (hv.inter_of_isOpen_left (LeviPerturbation.dense_common W.up)
    (ho.preimage continuous_subtype_val))
  rintro p ⟨hp, he⟩
  refine ⟨he, ?_⟩
  change E.project (W.up.chart.j p.val) ∈ N.strongLocus
  rw [W.project]
  exact interior_subset hp

end NormData

namespace NormDensityStatement
variable (h : NormDensityStatement.{u})
include h

theorem strong : StrongDensityStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ _ _ α θ φ N E hg ha
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  have : Smooth H.X.hom := E.downstairs.isConnectedReductive.smooth
  exact (NormData.rows_dense E (h _ _ _ _ N hg ha E.downstairs E.innerDown)).mono interior_subset

theorem ambient : AmbientDensityStatement.{u} := by
  intro F _ _ _ _ _ G H K J V _ _ _ _ _ _ _ _ _ _ _ α θ φ σ ψ E B W N hg ha
  exact NormData.ambient_dense W (h _ _ _ _ N hg ha E.downstairs E.innerDown)

theorem common : CommonDensityStatement.{u} := by
  intro F _ _ _ _ _ G M H K J V _ _ _ _ _ _ _ _ _ _ _ _ α β θ φ σ ψ E B W N n hg hm ha hb
  have hd := NormData.rows_dense B (h _ _ _ _ n hm hb B.downstairs B.innerDown)
  have he := NormData.ambient_dense W (h _ _ _ _ N hg ha E.downstairs E.innerDown)
  exact (hd.inter_of_isOpen_left he isOpen_interior).mono fun _ hx => ⟨interior_subset hx.1, hx.2⟩

theorem laws : RowLaws.{u} := RowLaws.of_density h.strong h.common h.ambient

end NormDensityStatement
end Langlands.Endoscopy.SimultaneousTransfer
