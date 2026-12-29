import Langlands.Stabilization.Geometric.RegularProjectionIntegrals
import Langlands.Stabilization.Geometric.RegularProjectionFibre

/-! Transport of centralizer volumes along rational orbits modulo central translations. -/

noncomputable section
set_option autoImplicit false
open Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Classical

namespace Langlands.Stabilization.Geometric.OrbitalLift

variable {H Z : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] [Group Z]

/-- A bi-invariant Haar measure on the centralizer, pushed to the ambient group. -/
def HaarImage (x : H) (σ : Measure H) : Prop :=
  ∃ (v : Measure (twistedCentralizer (MonoidHom.id _) x))
    (_ : v.IsHaarMeasure) (_ : v.IsMulRightInvariant), v.map Subtype.val = σ

variable {x : H} {σ : Measure H}

theorem HaarImage.move (h : HaarImage x σ) (g : H) (k : H) (hk : ∀ a, Commute k a) :
    HaarImage (k * MulAut.conj g x) (σ.map (fun b => g * b * g⁻¹)) := by
  unfold HaarImage
  rw [centralizer_mul _ k hk]
  have hx : MulAut.conj g x = twistedConj (MonoidHom.id H) g⁻¹ x := by
    simp [twistedConj,MulAut.conj_apply]
  rw [hx]
  obtain ⟨v,hv,hr,rfl⟩ := h
  let e := twistedCentralizerConj (MonoidHom.id H) g⁻¹ x
  refine ⟨v.map e,e.isHaarMeasure_map v,?_,?_⟩
  · exact map_twistedCentralizerConj_isMulRightInvariant (MonoidHom.id H) g⁻¹ x v
  · have ha : Measurable (fun b : H => g * b * g⁻¹) := by fun_prop
    erw [Measure.map_map measurable_subtype_coe e.continuous.measurable,
      Measure.map_map ha measurable_subtype_coe]
    change v.map (fun b => g⁻¹⁻¹ * b.val * g⁻¹) = _
    rw [inv_inv]
    rfl

variable [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]

theorem HaarImage.finite (h : HaarImage x σ) : SigmaFinite σ := by
  obtain ⟨v,hv,_,rfl⟩ := h
  have hc := isClosed_centralizer_id x
  have : LocallyCompactSpace (twistedCentralizer (MonoidHom.id _) x) := hc.locallyCompactSpace
  exact (MeasurableEmbedding.subtype_coe hc.measurableSet).sigmaFinite_map

omit [SecondCountableTopology H] in
theorem exists_haarImage (x : H)
    (hx : IsMulCommutative (twistedCentralizer (MonoidHom.id _) x)) : ∃ σ, HaarImage x σ := by
  let C := twistedCentralizer (MonoidHom.id _) x
  have : LocallyCompactSpace C := (isClosed_centralizer_id x).locallyCompactSpace
  have hr : (Measure.haar : Measure C).IsMulRightInvariant := by
    apply (forall_measure_preimage_mul_right_iff _).mp
    intro g S _
    rw [show (fun a : C => a * g) = (fun a => g * a) from
      funext fun a => hx.is_comm.comm a g]
    exact measure_preimage_mul _ _ _
  exact ⟨_,Measure.haar,inferInstance,hr,rfl⟩

variable (c : Z →* H) (hc : ∀ z g, Commute (c z) g)

omit [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] in
include hc in
private theorem compose (z t : Z) (g b a : H) :
    c z * MulAut.conj g (c t * MulAut.conj b a) = c (z*t) * MulAut.conj (g*b) a := by
  rw [map_mul,map_mul,MulAut.conj_apply g (c t),← (hc t g).eq,mul_inv_cancel_right]
  simp [MulAut.conj_apply,mul_assoc]

omit [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] in
include hc in
private theorem move_unique (h : HaarImage x σ)
    (ha : IsMulCommutative (twistedCentralizer (MonoidHom.id _) x))
    (hf : ∀ z g, c z * MulAut.conj g x = x → z = 1)
    {z t : Z} {g b : H} (e : c z * MulAut.conj g x = c t * MulAut.conj b x) :
    σ.map (fun y => g * y * g⁻¹) = σ.map (fun y => b * y * b⁻¹) := by
  have he := congrArg (fun y => c t⁻¹ * MulAut.conj b⁻¹ y) e
  rw [compose c hc,compose c hc,inv_mul_cancel,inv_mul_cancel,map_one,one_mul,map_one] at he
  have eq : z = t := (inv_mul_eq_one.mp (hf _ _ he)).symm
  subst z
  have hh : b⁻¹ * g ∈ twistedCentralizer (MonoidHom.id _) x := by
    rw [mem_twistedCentralizer,MonoidHom.id_apply]
    have hg : MulAut.conj (b⁻¹*g) x = x := by
      rw [inv_mul_cancel,map_one,one_mul] at he
      exact he
    rw [MulAut.conj_apply] at hg
    calc
      _ = (b⁻¹*g)⁻¹ * ((b⁻¹*g) * x * (b⁻¹*g)⁻¹) * (b⁻¹*g) := by rw [hg]
      _ = x := by group
  obtain ⟨v,_,_,rfl⟩ := h
  rw [Measure.map_map (by fun_prop) measurable_subtype_coe,
    Measure.map_map (by fun_prop) measurable_subtype_coe]
  apply congrArg (fun f => v.map f)
  funext a
  have comm : b⁻¹ * g * a.val = a.val * (b⁻¹ * g) :=
    congrArg Subtype.val (ha.is_comm.comm ⟨_,hh⟩ a)
  change g * a.val * g⁻¹ = b * a.val * b⁻¹
  calc
    _ = b * (b⁻¹ * g * a.val) * g⁻¹ := by group
    _ = _ := by rw [comm]; group

include hc in
/-- Choose Haar images coherently on the saturation of `R`. Each image is
transported from one of the supplied measures. Use zero off the saturation. -/
theorem transport_haarImages (R : H → Prop)
    (ha : ∀ a, R a → IsMulCommutative (twistedCentralizer (MonoidHom.id _) a))
    (hf : ∀ a, R a → ∀ z g, c z * MulAut.conj g a = a → z = 1)
    (v : ∀ a, R a → Measure H) (hv : ∀ a h, HaarImage a (v a h)) :
    ∃ f : H → Measure H, (∀ x, SigmaFinite (f x)) ∧
      (∀ x g z, f (c z * MulAut.conj g x) = (f x).map (fun b => g * b * g⁻¹)) ∧
      (∀ x, R x → HaarImage x (f x)) ∧
      ∀ x, R x → ∃ (a : H) (h : R a) (z : Z) (g : H),
        x = c z * MulAut.conj g a ∧ f x = (v a h).map (fun b => g * b * g⁻¹) := by
  let S (x : H) : Set H := {a | R a ∧ ∃ z g, x = c z * MulAut.conj g a}
  have mem (x : H) (hx : R x) : (S x).Nonempty :=
    ⟨x,hx,1,1,by simp⟩
  have eq (x g : H) (z : Z) : S (c z * MulAut.conj g x) = S x := by
    ext a
    constructor
    · rintro ⟨ha,t,b,e⟩
      refine ⟨ha,z⁻¹ * t,g⁻¹ * b,?_⟩
      rw [← compose c hc,← e,compose c hc,inv_mul_cancel,inv_mul_cancel,map_one,one_mul,map_one]
      rfl
    · rintro ⟨ha,t,b,rfl⟩
      exact ⟨ha,z*t,g*b,compose c hc z t g b a⟩
  let pick : {s : Set H // s.Nonempty} → H := fun s => s.property.some
  let a (x : H) (h : (S x).Nonempty) := pick ⟨S x,h⟩
  have spec (x : H) (h : (S x).Nonempty) : a x h ∈ S x := h.some_mem
  choose t b e using fun x h => (spec x h).2
  let f (x : H) : Measure H := if h : (S x).Nonempty then
    (v (a x h) (spec x h).1).map (fun y => b x h * y * (b x h)⁻¹) else 0
  have img (x : H) (h : (S x).Nonempty) : HaarImage x (f x) := by
    simp only [f,dite_eq_left h]
    have Hm := (hv (a x h) (spec x h).1).move (b x h) (c (t x h)) (hc _)
    rw [← e x h] at Hm
    exact Hm
  refine ⟨f,?_,?_,fun x hx => img x (mem x hx),?_⟩
  · intro x
    by_cases h : (S x).Nonempty
    · exact (img x h).finite
    · simp only [f,dite_eq_right h]
      infer_instance
  · intro x g z
    let y := c z * MulAut.conj g x
    have he : S y = S x := eq x g z
    change f y = _
    by_cases h : (S x).Nonempty
    · have hy : (S y).Nonempty := he.symm ▸ h
      have ea : a y hy = a x h := congrArg pick (Subtype.ext he)
      have move : y = c (z*t x h) * MulAut.conj (g*b x h) (a y hy) := by
        rw [ea,← compose c hc,← e x h]
      simp only [f,dite_eq_left h,dite_eq_left hy]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      refine (move_unique c hc (hv _ (spec y hy).1) (ha _ (spec y hy).1)
        (hf _ (spec y hy).1) ((e y hy).symm.trans move)).trans ?_
      have ev : v (a y hy) (spec y hy).1 = v (a x h) (spec x h).1 := by congr 1
      rw [ev]
      apply congrArg (fun k => (v (a x h) (spec x h).1).map k)
      funext u
      simp [mul_assoc]
    · have hy : ¬ (S y).Nonempty := he.symm ▸ h
      simp only [f,dite_eq_right h,dite_eq_right hy,Measure.map_zero]
  · intro x hx
    have h := mem x hx
    exact ⟨_,(spec x h).1,t x h,b x h,e x h,dite_eq_left h⟩

end Langlands.Stabilization.Geometric.OrbitalLift

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open OrbitalLift Ordinary.RationalTest RegularOrbit StableShift
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  pointSigma pointSigma_borel orbitMeasurableSpace orbitBorelSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {P : HaarFamily W V}

/-- The assigned images come from Haar measures at every strongly regular
point with trivial central stabilizer of its geometric class. -/
def Complete (P : HaarFamily W V) : Prop :=
  ∀ (i : V) (j : (M.localGroup i.val).Index) (x : ((M.localGroup i.val).component j).points),
    ((M.localGroup i.val).component j).StronglyRegular x →
    Free (W.localTorus i.val) ⟨j,x⟩ → HaarImage x (P.image i j x)

set_option maxHeartbeats 800000 in
theorem exists_complete (W : GlobalCentralTorus M) (V : Finset (Place F))
    (vol : ∀ (i : V) (j : (M.localGroup i.val).Index),
      Measure ((M.localGroup i.val).component j).points)
    (hμ : ∀ i j, (vol i j).IsHaarMeasure) (hr : ∀ i j, (vol i j).IsMulRightInvariant) :
    ∃ P : HaarFamily W V, P.ambient = vol ∧ P.Complete := by
  let R (i : V) (j : (M.localGroup i.val).Index) (x : ((M.localGroup i.val).component j).points) :=
    ((M.localGroup i.val).component j).StronglyRegular x ∧ Free (W.localTorus i.val) ⟨j,x⟩
  let c (i : V) (j : (M.localGroup i.val).Index) :=
    rationalPoints.map ((W.localTorus i.val).embed j)
  have hc (i : V) (j : (M.localGroup i.val).Index) (z : W.LocalPoints i.val) (g) :
      Commute (c i j z) g := commute_of_mem_center ((W.localTorus i.val).central j _ z) g
  have hf (i : V) (j : (M.localGroup i.val).Index) (x) (hx : R i j x) (z g)
      (e : c i j z * MulAut.conj g x = x) : z = 1 := by
    have h := Rel.of_conj (W.localTorus i.val) j x g z
    change Rel _ z ⟨j,c i j z * MulAut.conj g x⟩ _ at h
    rw [e] at h
    exact hx.2 z h
  choose v hv using fun i j x (hx : R i j x) => exists_haarImage x hx.1.commutative
  choose f hfin ht hi _ using fun i j =>
    transport_haarImages (c i j) (hc i j) (R i j) (fun _ hx => hx.1.commutative)
      (hf i j) (v i j) (hv i j)
  exact ⟨⟨vol,hμ,hr,f,hfin,ht⟩,rfl,fun i j x hx h => hi i j x ⟨hx,h⟩⟩

theorem nonempty_complete (W : GlobalCentralTorus M) (V : Finset (Place F)) :
    ∃ P : HaarFamily W V, P.Complete := by
  have hr (i : V) (j : (M.localGroup i.val).Index) :
      (Measure.haar : Measure ((M.localGroup i.val).component j).points).IsMulRightInvariant := by
    apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    intro g
    obtain ⟨a,ha⟩ := index_surjective M i.val j
    have hloc : ∃ C : Component F, Nonempty (ComponentLocalization C ((M.localGroup i.val).component j)) :=
      ⟨M.component a,ha ▸ ⟨(M.localization i.val).component a⟩⟩
    obtain ⟨_,⟨e⟩⟩ := hloc
    exact HeightHaar.component_modular e g
  obtain ⟨P,_,h⟩ := exists_complete W V (fun _ _ => Measure.haar) (fun _ _ => inferInstance) hr
  exact ⟨P,h⟩

theorem Complete.localAt (hp : P.Complete) (i : V) (j : (M.localGroup i.val).Index)
    (x : ((M.localGroup i.val).component j).points)
    (hx : ((M.localGroup i.val).component j).StronglyRegular x)
    (hf : Free (W.localTorus i.val) ⟨j,x⟩) :
    ∃ m : QuotientMeasure x, P.LocalAt i j m := by
  obtain ⟨v,hv,hr,he⟩ := hp i j x hx hf
  let C := twistedCentralizer (MonoidHom.id _) x
  have hc := isClosed_centralizer_id x
  have : LocallyCompactSpace C := hc.locallyCompactSpace
  have : SecondCountableTopology C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have ha := P.haar i j
  have har := P.right i j
  have : v.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (P.ambient i j).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν,hν⟩ := compatibleMeasureExists C hc (P.ambient i j) v
  exact ⟨⟨ν,hν.nonzero,hν.regular,hν.right_invariant⟩,v,hv,hr,he,hν⟩

theorem Complete.regularImages (hp : P.Complete) (ζ : W.Character) : P.RegularImages ζ := by
  rintro i ⟨r,δ,rfl⟩ a p h
  have ho : Occurs δ i p := occurs_iff_mem.mpr ⟨a,h⟩
  exact hp.localAt i p.1 p.2 ho.regular.1 ho.free

end Langlands.Stabilization.Geometric.HaarFamily
