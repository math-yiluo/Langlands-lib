import Langlands.Stabilization.Geometric.FullStableEpsilon

/-! # Measured stable germs and the central height condition -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Filter Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u t
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {P : HaarFamily W V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (R : ∀ i, P.Fibre i)

def fibrePoint : M.Points V := ⟨fun i => (R i).point.1,fun i => (R i).point.2⟩

def JointFibre (ζ : W.Character) (R : ∀ i, P.Fibre i) : Prop :=
  ∃ δ : ζ.RegularStableClass V, ∀ i, Occurs δ i (R i).point

include hV in
theorem jointFibre_iff : JointFibre ζ R ↔
    (fibrePoint R).2 ∈ W.domain V (fibrePoint R).1 ∧
    ∀ i, ∃ δ : ζ.RegularStableClass V, Occurs δ i (R i).point := by
  constructor
  · rintro ⟨δ,hδ⟩
    refine ⟨(joint_components δ).in_domain hV (x := fibrePoint R) ?_,fun i => ⟨δ,hδ i⟩⟩
    intro i
    obtain ⟨a,ha⟩ := occurs_iff_mem.mp (hδ i)
    exact ⟨a.val,a.property,ha⟩
  rintro ⟨hd,hs⟩
  choose t ht using hs
  have hj : Joint (fun i => componentsOf (t i) i) := by
    refine ⟨fibrePoint R,hd,?_⟩
    intro i
    obtain ⟨a,ha⟩ := occurs_iff_mem.mp (ht i)
    exact ⟨a.val,a.property,ha⟩
  obtain ⟨δ,he⟩ := joint_surjective hV _ hj
  refine ⟨δ,fun i => occurs_iff_mem.mpr ?_⟩
  have e : RegularOrbit.factors δ i = RegularOrbit.factors (t i) i := congrArg Subtype.val (congrFun he i)
  rw [e]
  exact occurs_iff_mem.mp (ht i)

include hV in
theorem fibre_unique {δ ε : ζ.RegularStableClass V}
    (hd : ∀ i, Occurs δ i (R i).point) (he : ∀ i, Occurs ε i (R i).point) : δ = ε :=
  eq_of_factors fun i => equal_of_common_point hV (hd i) (he i)

/-- A point in the same local height fibre modulo the centre, allowing geometric
conjugacy across components and local central translation. -/
def FibreLevel (k : M.Index) (base : W.domain V (M.indices V k)) (i : V) (r : P.Fibre i) : Prop :=
  ∃ y : M.factorPoints k i.val, RelatedAt W i r.point ⟨M.indices V k i,y⟩ ∧
    W.quotientHeight k (M.localHeight k i.val y).toAdd =
      W.quotientHeight k (M.localHeight k i.val (base.val i)).toAdd

include hV in
theorem fibre_domain (k : M.Index) (base : W.domain V (M.indices V k))
    (hr : ∀ i, FibreLevel k base i (R i)) : (fibrePoint R).2 ∈ W.domain V (fibrePoint R).1 := by
  choose y hy ht using hr
  let g : M.ComponentPoints V (M.indices V k) := fun i => y i
  refine domain_across hV (W := W) (x := fibrePoint R) (y := ⟨M.indices V k,g⟩) ?_ (fun i => hy i)
  have hb : base.val ∈ W.componentDomain V k :=
    (congrArg (fun U => base.val ∈ U) (W.domain_indices hV k)).mp base.property
  change g ∈ W.domain V (M.indices V k)
  rw [W.domain_indices hV]
  apply (W.mem_componentDomain_iff k V _).mpr
  replace hb := (W.mem_componentDomain_iff k V _).mp hb
  change W.quotientHeight k (M.height V k g).toAdd = 0
  rw [M.height_eq_sumHeight] at hb ⊢
  unfold sumHeight at hb ⊢
  rw [map_sum] at hb ⊢
  exact (Finset.sum_congr rfl fun i _ => ht i).trans hb

include hV in
theorem eventually_jointFibre (L : ∀ i, Filter (P.Fibre i)) (k : M.Index)
    (base : W.domain V (M.indices V k))
    (hs : ∀ i, ∀ᶠ r in L i, ∃ δ : ζ.RegularStableClass V, Occurs δ i r.point)
    (hl : ∀ i, ∀ᶠ r in L i, FibreLevel k base i r) :
    ∀ᶠ r in Filter.pi L, JointFibre ζ r :=
  ((eventually_pi hs).and (eventually_pi hl)).mono fun r hr =>
    (jointFibre_iff hV r).mpr ⟨fibre_domain hV r k base hr.2,hr.1⟩

variable {hV} {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N)

/-- The stable readings in the normalization of the individual measured lifts,
with zero extension outside the jointly occurring tuples. -/
def fibreReading (P : HaarFamily W V) : stableTarget B →ₗ[ℂ] ((∀ i, P.Fibre i) → ℂ) :=
  LinearMap.pi fun r => if hr : JointFibre ζ r then
    ((fibreCharacter ζ r : ℂ)⁻¹ * (ζ.onPlaces V (N.lifts hr.choose).centralOffset : ℂ)) •
      ((LinearMap.proj hr.choose).comp (scaledRead N (basisScale N))) else 0

theorem fibreReading_apply {δ : ζ.RegularStableClass V} (hr : ∀ i, Occurs δ i (R i).point)
    (x : stableTarget B) :
    fibreReading N P x R = (fibreCharacter ζ R : ℂ)⁻¹ *
      (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ) * scaledRead N (basisScale N) x δ := by
  have hj : JointFibre ζ R := ⟨δ,hr⟩
  rw [fibreReading,LinearMap.pi_apply,dite_eq_left hj,fibre_unique hV R hj.choose_spec hr]
  rfl

variable (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

local notation "D" => measuredPlaces K frame hζ

theorem fibreReading_restrict (hr : JointFibre ζ R) (x : P.LeviQ K frame hζ l s) :
    fibreReading N P (restrictLevi frame hζ l s hp c N hw x) R = leviRead frame hζ l s K P x R := by
  obtain ⟨δ,hδ⟩ := hr
  obtain ⟨f,rfl⟩ := (LinearMap.ker (P.leviValues frame hζ l s K)).mkQ_surjective x
  rw [fibreReading_apply R N hδ,restrictLevi_mk]
  change _ * _ * ((basisScale N δ : ℂ) * stableRead N ((D).stableSpan l s hV hp c B f) δ) =
    P.leviValues frame hζ l s K f R
  rw [mul_assoc,← mul_assoc (ζ.onPlaces V (N.lifts δ).centralOffset : ℂ),
    ← levi_weighted frame hζ l s hp c N hw R hδ,inv_mul_cancel_left₀ (Units.ne_zero _)]

variable (L : ∀ i, Filter (P.Fibre i)) {Γ : V → Type t}
    (A : ∀ i, (P.fibreTests K frame hζ i).Q →ₗ[ℂ] (Γ i → ℂ)) (j : ∀ i, Γ i)
    (hg : ∀ i, (LinearMap.proj (j i)).comp (A i) ∈ geometricAt (P.fibreTests K frame hζ i) (L i))
    (hj : ∀ᶠ r in Filter.pi L, JointFibre ζ r)

/-- Product of local geometric functionals through measured stable fibre germs. -/
def fibreGerm : stableTarget B →ₗ[ℂ] ℂ :=
  (measured (P.fibreTests K frame hζ) L A j hg).comp
    ((toGerm (Filter.pi L)).comp (fibreReading N P))

/-- Global regular classes met in a prescribed set of local presentations. -/
def metClasses (ζ : W.Character) (S : Set (∀ i, P.Fibre i)) : Set (ζ.RegularStableClass V) :=
  {δ | ∃ r ∈ S, ∀ i, Occurs δ i (r i).point}

theorem fibreGerm_vanish {S : Set (∀ i, P.Fibre i)} (hS : S ∈ Filter.pi L)
    (x : stableTarget B) (hx : ∀ δ ∈ metClasses ζ S, stableRead N x δ = 0) :
    fibreGerm N frame hζ L A j hg x = 0 := by
  have he : toGerm (Filter.pi L) (fibreReading N P x) = toGerm (Filter.pi L) 0 := by
    apply Germ.coe_eq.mpr
    filter_upwards [hS] with r hr
    change fibreReading N P x r = 0
    by_cases ho : JointFibre ζ r
    · obtain ⟨δ,hδ⟩ := ho
      rw [fibreReading_apply r N hδ]
      change _ * _ * ((basisScale N δ : ℂ) * stableRead N x δ) = 0
      rw [hx δ ⟨r,hr,hδ⟩,mul_zero,mul_zero]
    · rw [fibreReading,LinearMap.pi_apply,dite_eq_right ho,LinearMap.zero_apply]
  rw [fibreGerm,LinearMap.comp_apply,LinearMap.comp_apply,he,map_zero,map_zero]

/-- One finite combination of nearby regular stable sums works simultaneously
on any specified finite-dimensional space of tests. -/
theorem fibreGerm_interpolate {S : Set (∀ i, P.Fibre i)} (hS : S ∈ Filter.pi L)
    (T : Submodule ℂ (stableTarget B)) [FiniteDimensional ℂ T] :
    (fibreGerm N frame hζ L A j hg).domRestrict T ∈
      Submodule.span ℂ (Set.range fun δ : ↥(metClasses ζ S) =>
        ((LinearMap.proj δ.val).comp (stableRead N)).domRestrict T) := by
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro x hx
  exact fibreGerm_vanish N frame hζ L A j hg hS x.val fun δ hδ =>
    (Submodule.mem_iInf _).mp hx ⟨δ,hδ⟩

include hj in
theorem fibreGerm_restrict (x : P.LeviQ K frame hζ l s) :
    fibreGerm N frame hζ L A j hg (restrictLevi frame hζ l s hp c N hw x) =
      P.leviDistribution K frame hζ l s A x j := by
  have he : toGerm (Filter.pi L) (fibreReading N P (restrictLevi frame hζ l s hp c N hw x)) =
      toGerm (Filter.pi L) (leviRead frame hζ l s K P x) :=
    Germ.coe_eq.mpr (hj.mono fun r hr => fibreReading_restrict r N hw frame hζ l s hp c hr x)
  rw [fibreGerm, LinearMap.comp_apply, LinearMap.comp_apply, he]
  obtain ⟨f,rfl⟩ := (LinearMap.ker (P.leviValues frame hζ l s K)).mkQ_surjective x
  exact LeviEpsilon.measured_regular (P.fibreTests K frame hζ) L A j hg (D).places.embed
    (D).places.faithful s ((D).places.special l s) (D).places.ordinary f

end Langlands.Stabilization.Geometric.HaarFamily
