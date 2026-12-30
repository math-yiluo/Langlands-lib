import Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
import Langlands.Stabilization.Ordinary.Spectral.FibreCoefficients

/-! Inversion using the quotient by the joint height kernel, with free choice of section. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.QuotientIntegration

namespace Langlands.Stabilization.Ordinary.Spectral

namespace LocalHeightProduct

open CentralDatum.Level
attribute [local instance] Measures.haar secondCountableDomain

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

def label (g : L.Domain) : Base L := leftQuotientMap (subgroup L) g⁻¹

theorem label_eq (g h : L.Domain) : label L g = label L h ↔ joint L g = joint L h := by
  unfold label
  rw [leftQuotientMap_apply, leftQuotientMap_apply, Quotient.eq,
    QuotientGroup.rightRel_apply, inv_inv, MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one, eq_comm]

/-- The unique tuple of local translations taking one point to another of the same height. -/
def offset (g h : L.Domain) (e : label L g = label L h) : ∀ v, localKernel L v :=
  (coordinates L).symm ⟨g⁻¹ * h, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, (label_eq L g h).mp e, inv_mul_cancel]⟩

theorem translate_offset (g h : L.Domain) (e : label L g = label L h) :
    g * (coordinates L (offset L g h e)).val = h := by
  unfold offset
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact mul_inv_cancel_left g h

variable [LocallyOfFiniteType G.X.hom]
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure]

private theorem countableKernel (v : L.V) : SecondCountableTopology (localKernel L v) :=
  TopologicalSpace.Subtype.secondCountableTopology (localKernel L v : Set (PlaceGroupPoints F G v.val))

attribute [local instance] countableKernel

theorem measurable_offset {X : Type*} [MeasurableSpace X] {g h : X → L.Domain}
    (hg : Measurable g) (hh : Measurable h) (e : ∀ x, label L (g x) = label L (h x)) :
    Measurable fun x => offset L (g x) (h x) (e x) := by
  unfold offset
  exact (coordinates L).symm.continuous.measurable.comp (hg.inv.mul hh).subtype_mk

variable [MeasurableSpace (Base L)] [BorelSpace (Base L)]

/-- A normalization of the quotient measure together with one choice of section. -/
structure Slicing (m : L.Measures) where
  sectionAt : Base L → L.Domain
  measurable : Measurable sectionAt
  projects : Function.RightInverse sectionAt (label L)
  base : Measure (Base L)
  [finite : SigmaFinite base]
  initial : MeasurePreserving (fibres L dy sectionAt).point (base.prod (Measure.pi dy)) m.dg

attribute [local instance] Slicing.finite

def slicing (m : L.Measures) (hG : IsConnectedReductive G) : Slicing L dy m :=
  Classical.choice (show Nonempty (Slicing L dy m) from by
    obtain ⟨s,ν,hs,hr,hν,hp⟩ := exists_fibres L dy m hG
    exact ⟨⟨s,hs,hr,ν,hp⟩⟩)

variable {L dy} {m : L.Measures} (W : Slicing L dy m)

omit [BorelSpace (Base L)] in
/-- One and the same base measure works for every measurable section. -/
theorem Slicing.preserving {s : Base L → L.Domain} (hs : Measurable s)
    (hr : Function.RightInverse s (label L)) :
    MeasurePreserving (fibres L dy s).point (W.base.prod (Measure.pi dy)) m.dg := by
  have e (x) : label L (W.sectionAt x) = label L (s x) := (W.projects x).trans (hr x).symm
  let d (x) := offset L (W.sectionAt x) (s x) (e x)
  have hd : Measurable d := measurable_offset L W.measurable hs e
  have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
  have : ∀ v, SigmaFinite (dy v) := fun v => by infer_instance
  let shift (p : Base L × (∀ v, localKernel L v)) := (p.1,d p.1 * p.2)
  have hm : MeasurePreserving shift (W.base.prod (Measure.pi dy)) (W.base.prod (Measure.pi dy)) :=
    (MeasurePreserving.id W.base).skew_product ((hd.comp measurable_fst).mul measurable_snd)
      (ae_of_all _ fun x => (measurePreserving_mul_left (Measure.pi dy) (d x)).map_eq)
  have heq : (fibres L dy s).point = (fibres L dy W.sectionAt).point ∘ shift := by
    funext p
    let y : ∀ v, localKernel L v := p.2
    change s p.1 * (coordinates L y).val = W.sectionAt p.1 * (coordinates L (d p.1 * y)).val
    rw [map_mul, Subgroup.coe_mul, ← mul_assoc, translate_offset]
  rw [heq]
  exact W.initial.comp hm

end LocalHeightProduct

namespace FibreInversion

open KernelRank LocalHeightProduct
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  CentralDatum.Level.Measures.haar CentralDatum.Level.secondCountableDomain Slicing.finite

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi}
    (P : FibreInversion D M) {π : L.Rep.{0} M}
    {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

local notation "J" => L.atLevi M

/-- Inversion with arbitrary local Haar normalizations and any measurable height section. -/
theorem inversion_at_heights [MeasurableSpace (Base J)] [BorelSpace (Base J)]
    (T : LevelModel (E := E) J) (dy : ∀ v, Measure (localKernel J v)) [∀ v, (dy v).IsHaarMeasure]
    {s : Base J → (J).Domain} (hs : Measurable s) (hr : Function.RightInverse s (label J))
    (h : P.MatchesOnFibres (slicing J dy (D.measures M) (levi_reductive B M)).base (fibres J dy s)
      (T.realization (D.measures M) (B.group M).smooth (levi_reductive B M)) π) :
    (∑ j : P.Choices, P.coefficient j • (P.branch j).T.delta) = Finsupp.single π 1 ∧
      ∀ f : L.Tests S.ambient, P.endoscopic f = invariantCharacter D M π f := by
  let W := slicing J dy (D.measures M) (levi_reductive B M)
  exact P.inversion_on_level W.base (fibres J dy s) T (W.preserving hs hr) h

end FibreInversion
end Langlands.Stabilization.Ordinary.Spectral
