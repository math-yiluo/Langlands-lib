import Langlands.Stabilization.Geometric.OrbitalWeilProducts

/-! # Transport of Haar normalizations from the original orbital lifts -/

noncomputable section

open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Classical

universe u w
namespace Langlands.Stabilization.Geometric
open OrbitalLift GeometricTests Ordinary.RationalTest
attribute [local instance] orbitMeasurableSpace orbitBorelSpace

namespace OrbitalLift
section Transport
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    {D : Subgroup H} {x : D}

private def subgroupWeil (C : Subgroup H) (B : Subgroup D)
    (e : ∀ u : D, u ∈ B ↔ u.val ∈ C)
    (ν : @Measure (LeftQuotient B) (borel _)) (μ σ : Measure H) : Prop :=
  letI := borel (LeftQuotient B)
  letI := borel (LeftQuotient C)
  letI : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  ∃ (η : Measure C) (_ : η.IsHaarMeasure) (_ : η.IsMulRightInvariant),
    η.map Subtype.val = σ ∧ IsCompatible C μ η (ν.map (subgroupQuotientMap D C B e))

/-- The quotient measure pushed from the subgroup to the ambient quotient
satisfies the Weil formula with ambient measure `μ` and centralizer image `σ`. -/
def NormalizedAt (m : QuotientMeasure x) (μ σ : Measure H) : Prop :=
  subgroupWeil _ _ (mem_centralizer_subgroup_iff D x) m.ν μ σ

private theorem subgroupWeil_congr {C C' : Subgroup H} {B B' : Subgroup D}
    (hc : C' = C) (hb : B' = B) (e : ∀ u : D, u ∈ B ↔ u.val ∈ C)
    (e' : ∀ u : D, u ∈ B' ↔ u.val ∈ C')
    {ν : @Measure (LeftQuotient B) (borel _)} {ν' : @Measure (LeftQuotient B') (borel _)}
    (he : HEq ν' ν) {μ σ : Measure H} (h : subgroupWeil C B e ν μ σ) :
    subgroupWeil C' B' e' ν' μ σ := by
  subst C'
  subst B'
  rwa [eq_of_heq he]

namespace NormalizedAt
variable {m : QuotientMeasure x} {μ σ : Measure H}

theorem central (h : NormalizedAt m μ σ) (t : D) (ht : ∀ a, Commute t.val a)
    {m' : QuotientMeasure (t * x)} (he : HEq m'.ν m.ν) :
    NormalizedAt m' μ σ :=
  subgroupWeil_congr (centralizer_mul x.val t.val ht)
    (centralizer_mul x t fun a => Subtype.ext (ht a.val).eq)
    (mem_centralizer_subgroup_iff D x) (mem_centralizer_subgroup_iff D (t * x)) he h

theorem move [μ.IsHaarMeasure] (h : NormalizedAt m μ σ) (g : D) :
    NormalizedAt (m.move g) μ (σ.map (fun a => g.val⁻¹ * a * g.val)) := by
  let y := twistedConj (MonoidHom.id _) g x
  let e := twistedCentralizerConj (MonoidHom.id H) g.val x.val
  let q := twistedQuotientConj (MonoidHom.id H) g.val x.val
  let r := twistedQuotientConj (MonoidHom.id D) g x
  let i := subgroupQuotientMap D _ _ (mem_centralizer_subgroup_iff D x)
  let j := subgroupQuotientMap D _ _ (mem_centralizer_subgroup_iff D y)
  have hi : Measurable i := (continuous_subgroupQuotientMap D _ _
    (mem_centralizer_subgroup_iff D x)).measurable
  have hj : Measurable j := (continuous_subgroupQuotientMap D _ _
    (mem_centralizer_subgroup_iff D y)).measurable
  obtain ⟨η,hη,hr,hσ,hw⟩ := h
  refine ⟨η.map e,e.isHaarMeasure_map η,?_,?_,?_⟩
  · exact map_twistedCentralizerConj_isMulRightInvariant (MonoidHom.id H) g.val x.val η
  · have ha : Measurable (fun a : H => g.val⁻¹ * a * g.val) := by fun_prop
    erw [← hσ,Measure.map_map measurable_subtype_coe e.continuous.measurable,
      Measure.map_map ha measurable_subtype_coe]
    rfl
  · have hc := isCompatible_twistedQuotientConj (MonoidHom.id H) g.val x.val η μ
      (m.ν.map i) hw
    have he : (m.ν.map r).map j = (m.ν.map i).map q := by
      rw [Measure.map_map hj r.measurable,Measure.map_map q.measurable hi]
      exact congrArg (fun f => m.ν.map f)
        (funext fun a => Quotient.inductionOn a fun _ => rfl)
    change IsCompatible _ μ (η.map e) ((m.ν.map r).map j)
    erw [he]
    exact hc

end NormalizedAt
end Transport
end OrbitalLift

open scoped CategoryTheory.MonObj
open Langlands.GroupScheme
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable

local instance pointSigma {k : Type*} [Field k] [CharZero k] [TopologicalSpace k]
    (C : Component k) : MeasurableSpace C.points := borel _

local instance pointSigma_borel {k : Type*} [Field k] [CharZero k] [TopologicalSpace k]
    (C : Component k) : BorelSpace C.points := ⟨rfl⟩

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    (W : GlobalCentralTorus M) (V : Finset (Place F))

/-- Ambient Haar measures and a covariant family of centralizer images.
An image is permitted to be zero away from the points used for normalization. -/
structure HaarFamily where
  ambient : ∀ (i : V) (j : (M.localGroup i.val).Index),
    Measure ((M.localGroup i.val).component j).points
  haar : ∀ i j, (ambient i j).IsHaarMeasure
  right : ∀ i j, (ambient i j).IsMulRightInvariant
  image : ∀ (i : V) (j : (M.localGroup i.val).Index),
    ((M.localGroup i.val).component j).points → Measure ((M.localGroup i.val).component j).points
  finite : ∀ i j a, SigmaFinite (image i j a)
  transport : ∀ i j a g (z : W.LocalPoints i.val),
    image i j (rationalPoints.map ((W.localTorus i.val).embed j) z * MulAut.conj g a) =
      (image i j a).map (fun b => g * b * g⁻¹)

namespace HaarFamily
variable {W V} (P : HaarFamily W V) {j k : M.Indices V} {x : W.domain V j}
    {y : W.domain V k}

def At (m : QuotientMeasure x) : Prop :=
  NormalizedAt m (Measure.pi fun i => P.ambient i (j i))
    (Measure.pi fun i => P.image i (j i) (x.val i))

theorem image_transport (g : M.ComponentPoints V j) (z : W.Points V)
    (a : M.ComponentPoints V j) :
    Measure.pi (fun i => P.image i (j i) ((W.embedAt V j z * MulAut.conj g a) i)) =
      (Measure.pi fun i => P.image i (j i) (a i)).map (fun b => g * b * g⁻¹) := by
  let f := fun (i : V) (b : ((M.localGroup i.val).component (j i)).points) => g i * b * (g i)⁻¹
  have h (i : V) : P.image i (j i) ((W.embedAt V j z * MulAut.conj g a) i) =
      (P.image i (j i) (a i)).map (f i) :=
    P.transport i (j i) (a i) (g i) (z i)
  have hσ : ∀ i, SigmaFinite ((P.image i (j i) (a i)).map (f i)) :=
    fun i => (h i) ▸ P.finite _ _ _
  rw [funext h]
  exact (Measure.pi_map_pi («μ» := fun i => P.image i (j i) (a i)) (f := f)
    (fun i => (show Measurable (f i) by unfold f; fun_prop).aemeasurable)).symm

theorem moved {ζ : W.Character} (T : GeometricTests ζ V)
    {m : QuotientMeasure x} {n : QuotientMeasure y} {z : W.Points V}
    (hm : P.At m) (h : MovedBy m n z) : P.At n := by
  obtain ⟨g,e,he⟩ := h
  obtain rfl : k = j := congrArg Sigma.fst e
  let t : W.domain V k := ⟨W.embedAt V k z,T.center_mem k z⟩
  have ht (a : M.ComponentPoints V k) : Commute t.val a :=
    (mul_inv_eq_iff_eq_mul.mp (W.conj_embedAt k a z)).symm
  have hy : y = t * twistedConj (MonoidHom.id _) g⁻¹ x := by
    apply Subtype.ext
    rw [twistedConj_apply,inv_inv]
    exact eq_of_heq (Sigma.mk.inj e).2
  subst y
  have hh : ∀ i, (P.ambient i (k i)).IsHaarMeasure := fun i => P.haar i (k i)
  unfold At at hm ⊢
  apply NormalizedAt.central _ t ht he
  have hmove := hm.move g⁻¹
  have hi : (t * twistedConj (MonoidHom.id _) g⁻¹ x).val =
      W.embedAt V k z * MulAut.conj g.val x.val := by
    rw [twistedConj_apply,inv_inv]
    rfl
  rw [hi,P.image_transport]
  simp only [Subgroup.coe_inv,inv_inv] at hmove
  exact hmove

open LeviMeasuredPlaces
variable {ζ : W.Character} {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    {δ : ζ.RegularStableClass V} {K : ArchCompact W V} {D : LeviMeasuredPlaces.{u,w} ζ K}
    (N : B.RegularNormalization)

/-- The Weil formula tested at the original representatives in the regular sums. -/
def OnLifts : Prop :=
  ∀ δ c, P.At ((N.lifts δ).measure c)

theorem on_transported (h : P.OnLifts N) (A : D.FactorChoice δ)
    (p : FactorChoice.Allowed δ) : P.At (A.transported N p) :=
  P.moved T (h δ _) (A.transported_spec N p)

def LocalAt (i : V) (l : (M.localGroup i.val).Index)
    {a : ((M.localGroup i.val).component l).points} (n : QuotientMeasure a) : Prop :=
  ∃ (vol : Measure (twistedCentralizer (MonoidHom.id _) a))
    (_ : vol.IsHaarMeasure) (_ : vol.IsMulRightInvariant),
      vol.map Subtype.val = P.image i l a ∧ IsCompatible _ (P.ambient i l) vol n.ν

theorem normalized (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) {m : QuotientMeasure x}
    (hm : P.At m) (n : ∀ i : V, QuotientMeasure (x.val i))
    (hn : ∀ i, P.LocalAt i (j i) (n i)) : WeilNormalized hV m n := by
  unfold LocalAt at hn
  choose vol hvol hr he hw using hn
  let R : WeilData x.val n :=
    ⟨fun i => P.ambient i (j i),vol,fun i => P.haar i (j i),fun i => P.right i (j i),hvol,hr,hw⟩
  obtain ⟨volC,hvolC,hR,hi,hc⟩ := hm
  refine ⟨R,volC,hvolC,hR,?_,hc⟩
  exact hi.trans (congrArg Measure.pi (funext he)).symm

theorem compatible (h : P.OnLifts N) (A : D.FactorChoice δ)
    (n : ∀ i (q : (D.places.tests i).Index), QuotientMeasure (D.argument i q).y)
    (hn : ∀ (p : FactorChoice.Allowed δ) i, P.LocalAt i
      (D.argument i (A.indices p.val i)).j (n i (A.indices p.val i))) :
    A.WeilCompatible N n :=
  fun p => P.normalized T.arch (P.on_transported N h A p) _ (hn p)

end HaarFamily
end Langlands.Stabilization.Geometric
