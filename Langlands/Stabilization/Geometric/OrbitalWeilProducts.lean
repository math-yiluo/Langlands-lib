import Langlands.Stabilization.Geometric.LeviShiftedMeasures

/-! # Weil normalization on central height fibres -/

noncomputable section

open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Classical NNReal ENNReal

universe u w
namespace Langlands.Stabilization.Geometric
open OrbitalLift GeometricTests Ordinary.RationalTest Descent
attribute [local instance] orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

namespace OrbitalLift
section Product
variable {I : Type*} [Fintype I] {G : I → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)] [∀ i, T2Space (G i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (y : ∀ i, G i) (n : ∀ i, QuotientMeasure (y i))

/-- Local Haar measures specifying the local quotient measures by Weil integration. -/
structure WeilData where
  ambient : ∀ i, Measure (G i)
  stabilizer : ∀ i, Measure (twistedCentralizer (MonoidHom.id (G i)) (y i))
  haar : ∀ i, (ambient i).IsHaarMeasure
  right : ∀ i, (ambient i).IsMulRightInvariant
  haarSub : ∀ i, (stabilizer i).IsHaarMeasure
  rightSub : ∀ i, (stabilizer i).IsMulRightInvariant
  weil : ∀ i, letI := rightSub i
    IsCompatible _ (ambient i) (stabilizer i) (n i).ν

namespace WeilData
variable {y n} (R : WeilData y n) (ν : Measure (OrbitSpace y))

/-- Compatibility on the full group with the local Haar normalizations.
The centralizer measure is compared in the ambient product by inclusion. -/
def Compatible : Prop :=
  ∃ (η : Measure (twistedCentralizer (MonoidHom.id _) y))
    (_ : η.IsHaarMeasure) (_ : η.IsMulRightInvariant),
    η.map Subtype.val = Measure.pi (fun i => (R.stabilizer i).map Subtype.val) ∧
      IsCompatible _ (Measure.pi R.ambient) η ν

theorem compatible_iff :
    R.Compatible ν ↔ ν.map (piCentralizerQuotientHomeomorph y) =
      Measure.pi (fun i => (n i).ν) := by
  let C := fun i => twistedCentralizer (MonoidHom.id (G i)) (y i)
  let D := twistedCentralizer (MonoidHom.id _) y
  have hc : ∀ i, IsClosed (C i : Set (G i)) := fun i => isClosed_centralizer_id (y i)
  have := R.haar
  have := R.right
  have := R.haarSub
  have := R.rightSub
  constructor
  · rintro ⟨η,hη,hr,he,hw⟩
    exact (measurePreserving_piLeftQuotientHomeomorph C D (mem_twistedCentralizer_pi y)
      hc R.ambient R.stabilizer η (fun i => (n i).ν) ν R.weil hw he).map_eq
  · intro h
    obtain ⟨η,hη,hr,he,ν',hw,hν⟩ := exists_compatible_piLeftQuotient C D
      (mem_twistedCentralizer_pi y) hc R.ambient R.stabilizer R.haarSub R.rightSub
      (fun i => (n i).ν) R.weil
    have eq : ν = ν' := (piCentralizerQuotientHomeomorph y).measurableEmbedding
      |>.map_injective (h.trans hν.map_eq.symm)
    exact ⟨η,hη,hr,he,eq.symm ▸ hw⟩

theorem compatible_map_iff {H : Type*} [Group H] [TopologicalSpace H] {x : H}
    (e : OrbitSpace x ≃ₜ OrbitSpace y) (m : QuotientMeasure x) :
    R.Compatible (m.ν.map e) ↔
      m.ν = (Measure.pi fun i => (n i).ν).map
        (e.trans (piCentralizerQuotientHomeomorph y)).symm := by
  rw [R.compatible_iff, Measure.map_map (piCentralizerQuotientHomeomorph y).measurable
    e.measurable]
  let f := e.trans (piCentralizerQuotientHomeomorph y)
  change m.ν.map f = _ ↔ m.ν = _
  constructor
  · intro h
    rw [← h,Measure.map_map f.symm.measurable f.measurable]
    simp [f]
  · intro h
    rw [h,Measure.map_map f.measurable f.symm.measurable]
    simp [f]

end WeilData
end Product

theorem scale_one_of_equal {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {x : H} {m n : QuotientMeasure x} (h : m.ν = n.ν) : orbitalScale m n = 1 := by
  obtain ⟨U,h₀,h₁,he⟩ := massRatio_scale m n
  apply ENNReal.coe_injective
  apply (ENNReal.mul_left_inj h₀ h₁).mp
  rw [← he,h,ENNReal.coe_one,one_mul]

open scoped CategoryTheory.MonObj
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) {x : W.domain V j}
    (m : QuotientMeasure x) (n : ∀ i : V, QuotientMeasure (x.val i))

/-- Ambient and stabilizer Haar normalizations on the unrestricted product,
using the inclusion of the height domain to identify the quotient spaces. -/
def WeilNormalized : Prop :=
  letI : ∀ i : V, MeasurableSpace ((M.localGroup i.val).component (j i)).points :=
    fun _ => borel _
  letI : ∀ i : V, BorelSpace ((M.localGroup i.val).component (j i)).points :=
    fun _ => ⟨rfl⟩
  ∃ R : WeilData x.val n, R.Compatible (m.ν.map
    (centralQuotient (W.domain V j) (closed_domain W V j) (W.heightCorrection hV j) x))

theorem weilNormalized_iff :
    WeilNormalized hV m n ↔
      (letI : ∀ i : V, MeasurableSpace ((M.localGroup i.val).component (j i)).points :=
         fun _ => borel _
       letI : ∀ i : V, BorelSpace ((M.localGroup i.val).component (j i)).points :=
         fun _ => ⟨rfl⟩
       Nonempty (WeilData x.val n)) ∧ m.ν = (productMeasure hV x n).ν := by
  let : ∀ i : V, MeasurableSpace ((M.localGroup i.val).component (j i)).points :=
    fun _ => borel _
  let : ∀ i : V, BorelSpace ((M.localGroup i.val).component (j i)).points :=
    fun _ => ⟨rfl⟩
  let e := centralQuotient (W.domain V j) (closed_domain W V j) (W.heightCorrection hV j) x
  constructor
  · rintro ⟨R,hR⟩
    exact ⟨⟨R⟩,(R.compatible_map_iff e m).mp hR⟩
  · rintro ⟨⟨R⟩,he⟩
    exact ⟨R,(R.compatible_map_iff e m).mpr he⟩

end OrbitalLift

namespace LeviMeasuredPlaces
open scoped CategoryTheory.MonObj
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    {δ : ζ.RegularStableClass V} {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (A : D.FactorChoice δ) (N : B.RegularNormalization)
    (n : ∀ i (q : (D.places.tests i).Index), QuotientMeasure (D.argument i q).y)

def FactorChoice.WeilCompatible : Prop :=
  ∀ p : FactorChoice.Allowed δ, WeilNormalized T.arch (A.transported N p)
    (fun i => n i (A.indices p.val i))

theorem FactorChoice.volumeScale_one (h : A.WeilCompatible N n) (p : FactorChoice.Allowed δ) :
    A.volumeScale N p n = 1 :=
  scale_one_of_equal ((weilNormalized_iff _ _ _).mp (h p)).2.symm

theorem weil_factors (h : D.CoversRegular)
    (hw : ∀ δ, (localChoices h δ).WeilCompatible N n) :
    ∃ a : ζ.RegularStableClass V → ℂˣ, ∀ δ (p : FactorChoice.Allowed δ),
      (localChoices h δ).ratio N p = a δ *
        ∏ i, localRatios h (D.shifted n).weight δ i (p.val i) := by
  apply (D.shifted n).uniform_factors N h
  intro δ
  apply (localChoices h δ).matches_of_constant N n
  intro p q
  exact ((localChoices h δ).volumeScale_one N n (hw δ) p).trans
    ((localChoices h δ).volumeScale_one N n (hw δ) q).symm

end LeviMeasuredPlaces
end Langlands.Stabilization.Geometric
