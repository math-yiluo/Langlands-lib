import Langlands.Stabilization.Elliptic.KottwitzBoundary
import Langlands.Stabilization.Elliptic.KottwitzGroupProof
import Langlands.Stabilization.Coefficient.KerOneProof
import Mathlib.Algebra.Category.Grp.Injective

/-! # The connecting map for the regular elliptic Kottwitz group

This module proves `KottwitzBoundaryStatement`. An element `κ` of `kottwitzGroup a` is a
Galois-fixed character of the cocharacter lattice of `T₁`; it extends to a character `t` of
the cocharacter lattice of `T` because `ℂˣ` is divisible and the coroot map is injective. The
coboundary `σ ↦ σ(t) - t` is trivial on the coroot image, so it descends to a cocycle with
values in the complex points of the dual centre; its class is the connecting map. The
helpers live in the namespace `KottwitzBoundaryProof`. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Galois GaloisCohomology ProfiniteCohomology
open Coefficient Multiplicative Endoscopy.LocalDuality

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KottwitzBoundaryProof

section Cocycles

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]

/-- The value of a degree-one cocycle at a group element. -/
def ev {A : Rep.{0} ℤ P} [IsSmoothRep A] (z : cocycles A 1) (g : P) : A :=
  (((cochains A).iCycles 1).hom z).1 (fun _ => g)

theorem ev_add {A : Rep.{0} ℤ P} [IsSmoothRep A] (z z' : cocycles A 1) (g : P) :
    ev (z + z') g = ev z g + ev z' g := by
  unfold ev
  rw [map_add]
  rfl

theorem ev_sub {A : Rep.{0} ℤ P} [IsSmoothRep A] (z z' : cocycles A 1) (g : P) :
    ev (z - z') g = ev z g - ev z' g := by
  unfold ev
  rw [map_sub]
  rfl

theorem ev_zero {A : Rep.{0} ℤ P} [IsSmoothRep A] (g : P) : ev (0 : cocycles A 1) g = 0 := by
  unfold ev
  rw [map_zero]
  rfl

theorem ev_cocyclesMap {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (φ : P →ₜ* Q) {A : Rep.{0} ℤ Q} {B : Rep.{0} ℤ P} [IsSmoothRep A] [IsSmoothRep B]
    (f : Rep.res (φ : P →* Q) A ⟶ B) (z : cocycles A 1) (g : P) :
    ev ((cocyclesMap φ f 1).hom z) g = f.hom (ev (P := Q) (A := A) z (φ g)) := by
  unfold ev
  rw [iCycles_cyclesMap_apply]
  rfl

theorem map_cohomologyπ {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    (φ : P →ₜ* Q) {A : Rep.{0} ℤ Q} {B : Rep.{0} ℤ P} [IsSmoothRep A] [IsSmoothRep B]
    (f : Rep.res (φ : P →* Q) A ⟶ B) (z : cocycles A 1) :
    (ProfiniteCohomology.map φ f 1).hom ((cohomologyπ A 1).hom z) =
      (cohomologyπ B 1).hom ((cocyclesMap φ f 1).hom z) :=
  homologyMap_homologyπ_apply _ _ _

end Cocycles

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

section Points

/-- Complex points of the dual torus, in additive coordinates. -/
abbrev TorusPoints := a.lattice K →ₗ[ℤ] Additive ℂˣ

/-- Complex points of the dual centre, in additive coordinates. -/
abbrev CentrePoints := a.atChoice K →ₗ[ℤ] Additive ℂˣ

/-- Additive coordinates of a complex point of the dual torus. -/
def addPoint (t : Multiplicative (a.lattice K) →* ℂˣ) : TorusPoints a :=
  (MonoidHom.toAdditiveRight t).toIntLinearMap

theorem addPoint_apply (t : Multiplicative (a.lattice K) →* ℂˣ) (x : a.lattice K) :
    addPoint a t x = Additive.ofMul (t (ofAdd x)) := rfl

/-- Multiplicative form of additive coordinates. -/
def mulPoint (f : TorusPoints a) : Multiplicative (a.lattice K) →* ℂˣ :=
  AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom

theorem mulPoint_apply (f : TorusPoints a) (x : a.lattice K) :
    mulPoint a f (ofAdd x) = (f x).toMul := rfl

theorem addPoint_mulPoint (f : TorusPoints a) : addPoint a (mulPoint a f) = f := rfl

theorem addPoint_mul (t s : Multiplicative (a.lattice K) →* ℂˣ) :
    addPoint a (t * s) = addPoint a t + addPoint a s := rfl

theorem addPoint_one : addPoint a 1 = 0 := rfl

/-- The Galois action on complex points of the dual torus. -/
def torusAct (σ : Γ) : TorusPoints a →ₗ[ℤ] TorusPoints a := (centreRep (torusAction a)).ρ σ

theorem torusAct_apply (σ : Γ) (f : TorusPoints a) (x : a.lattice K) :
    torusAct a σ f x = f (torusAction a σ⁻¹ x) := rfl

theorem torusAct_mul (g h : Γ) (f : TorusPoints a) :
    torusAct a (g * h) f = torusAct a g (torusAct a h f) := by
  unfold torusAct
  rw [map_mul]
  rfl

/-- The Galois action on complex points of the dual centre. -/
def centreAct (σ : Γ) : CentrePoints a →ₗ[ℤ] CentrePoints a :=
  (centreRep (centreAction a)).ρ σ

/-- Pullback of complex characters along the projection onto the fundamental group. -/
def incl : CentrePoints a →ₗ[ℤ] TorusPoints a := LinearMap.lcomp ℤ (Additive ℂˣ) (a.projection K)

theorem incl_apply (w : CentrePoints a) (x : a.lattice K) :
    incl a w x = w (a.projection K x) := rfl

theorem incl_centreAct (σ : Γ) (w : CentrePoints a) :
    incl a (centreAct a σ w) = torusAct a σ (incl a w) := rfl

theorem incl_injective : Function.Injective (incl a) := by
  intro w w' h
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := (a.corootImage K).mkQ_surjective q
  exact LinearMap.congr_fun h x

theorem incl_coroot (w : CentrePoints a) (y : a.scLattice K) :
    incl a w (a.corootMap K y) = 0 := by
  rw [incl_apply]
  have h : a.projection K (a.corootMap K y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩
  rw [h, map_zero]

/-- Descent to the dual centre of a point trivial on the coroot image. -/
def descend (f : TorusPoints a) (hf : ∀ y, f (a.corootMap K y) = 0) : CentrePoints a :=
  (a.corootImage K).liftQ f (by
    rintro _ ⟨y, rfl⟩
    exact hf y)

theorem incl_descend (f : TorusPoints a) (hf : ∀ y, f (a.corootMap K y) = 0) :
    incl a (descend a f hf) = f := rfl

/-- Points with the same restriction to the preimage torus differ on the coroot image
by zero. -/
theorem sub_coroot {t s : Multiplicative (a.lattice K) →* ℂˣ} (h : toScDual a t = toScDual a s)
    (y : a.scLattice K) : (addPoint a t - addPoint a s) (a.corootMap K y) = 0 := by
  rw [LinearMap.sub_apply, sub_eq_zero]
  exact congrArg Additive.ofMul (DFunLike.congr_fun h (ofAdd y))

/-- A lift whose restriction to the preimage torus is fixed has coboundary trivial
on the coroot image. -/
theorem coboundary_coroot {t : Multiplicative (a.lattice K) →* ℂˣ}
    (ht : toScDual a t ∈ fixedDual (scAction a)) (σ : Γ) (y : a.scLattice K) :
    (torusAct a σ (addPoint a t) - addPoint a t) (a.corootMap K y) = 0 := by
  rw [LinearMap.sub_apply, torusAct_apply, addPoint_apply, addPoint_apply, sub_eq_zero]
  erw [a.corootMap_galois]
  exact congrArg Additive.ofMul (ht σ⁻¹ y)

/-- Extension of complex characters along the injective coroot map. -/
theorem exists_lift (κ : Multiplicative (a.scLattice K) →* ℂˣ) :
    ∃ t : Multiplicative (a.lattice K) →* ℂˣ, toScDual a t = κ := by
  let : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.toMul.ne_zero (hy.symm.trans (zero_pow hn))
    exact ⟨Additive.ofMul (Units.mk0 y hy0), Units.ext hy⟩
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (a.corootMap K).toAddMonoidHom (a.corootMap_injective K) (MonoidHom.toAdditiveRight κ)
  refine ⟨AddMonoidHom.toMultiplicativeLeft ψ, MonoidHom.ext fun y => ?_⟩
  exact congrArg Additive.toMul (DFunLike.congr_fun hψ y.toAdd)

end Points

variable [NumberField F]

theorem centre_smooth : IsSmoothRep (centreRep (centreAction a)) :=
  centreRep_smooth _ (centreAction_open a)

theorem torus_smooth : IsSmoothRep (centreRep (torusAction a)) :=
  centreRep_smooth _ (torusAction_open a)

attribute [local instance] centre_smooth torus_smooth

theorem torusAct_locallyConstant (f : TorusPoints a) :
    IsLocallyConstant fun σ : Γ => torusAct a σ f :=
  isLocallyConstant_apply (centreRep (torusAction a)) f

section Boundary

/-- The value of a cocycle of the dual centre, as a complex point of the dual centre. -/
def evC (z : cocycles (centreRep (centreAction a)) 1) (σ : Γ) : CentrePoints a :=
  (((cochains (centreRep (centreAction a))).iCycles 1).hom z).1 (fun _ => σ)

theorem evC_eq (z : cocycles (centreRep (centreAction a)) 1) (σ : Γ) : evC a z σ = ev z σ := rfl

/-- `z` is the coboundary of the lift `t`, read in the dual centre. -/
def IsBoundary (t : Multiplicative (a.lattice K) →* ℂˣ)
    (z : cocycles (centreRep (centreAction a)) 1) : Prop :=
  ∀ σ : Γ, incl a (ev z σ) = torusAct a σ (addPoint a t) - addPoint a t

theorem exists_isBoundary {t : Multiplicative (a.lattice K) →* ℂˣ}
    (ht : toScDual a t ∈ fixedDual (scAction a)) : ∃ z, IsBoundary a t z := by
  let f : Γ → CentrePoints a := fun σ => descend a _ (coboundary_coroot a ht σ)
  have hf (σ : Γ) : incl a (f σ) = torusAct a σ (addPoint a t) - addPoint a t :=
    incl_descend a _ _
  have hlc : IsLocallyConstant f := by
    refine IsLocallyConstant.desc f (incl a) ?_ (incl_injective a)
    have e : (incl a ∘ f) = fun σ => torusAct a σ (addPoint a t) - addPoint a t :=
      funext hf
    rw [e]
    exact (torusAct_locallyConstant a _).sub (IsLocallyConstant.const _)
  have hmul (g h : Γ) : f (g * h) = f g + centreAct a g (f h) := by
    apply incl_injective a
    rw [map_add, incl_centreAct, hf, hf, hf, torusAct_mul, map_sub]
    abel
  obtain ⟨z, hz⟩ := exists_cocycles_one_of_crossedHom (A := centreRep (centreAction a)) f hlc hmul
  refine ⟨z, fun σ => ?_⟩
  have e : evC a z σ = f σ := hz σ
  rw [← evC_eq, e, hf]

/-- Coboundaries of two lifts with the same restriction have the same class. -/
theorem class_eq {t s : Multiplicative (a.lattice K) →* ℂˣ}
    {z w : cocycles (centreRep (centreAction a)) 1} (hz : IsBoundary a t z)
    (hw : IsBoundary a s w) (h : toScDual a t = toScDual a s) :
    (cohomologyπ _ 1).hom z = (cohomologyπ _ 1).hom w := by
  rw [← sub_eq_zero, ← map_sub, cohomologyπ_one_eq_zero_iff]
  refine ⟨descend a _ (sub_coroot a h), fun σ => ?_⟩
  apply incl_injective a
  change incl a (ev (z - w) σ) = incl a (centreAct a σ _ - _)
  rw [ev_sub, map_sub, hz, hw, map_sub, incl_centreAct, incl_descend, map_sub]
  abel

/-- A boundary cocycle is determined by its formula on cocharacters. -/
theorem isBoundary_iff (t : Multiplicative (a.lattice K) →* ℂˣ)
    (z : cocycles (centreRep (centreAction a)) 1) :
    IsBoundary a t z ↔ ∀ (σ : Γ) (x : a.lattice K),
      evC a z σ (a.projection K x) =
        Additive.ofMul (t (ofAdd (torusAction a σ⁻¹ x)) / t (ofAdd x)) := by
  constructor
  · intro h σ x
    refine (LinearMap.congr_fun (h σ) x).trans ?_
    rw [LinearMap.sub_apply, torusAct_apply, addPoint_apply, addPoint_apply, ofMul_div]
  · intro h σ
    apply LinearMap.ext
    intro x
    refine (h σ x).trans ?_
    rw [LinearMap.sub_apply, torusAct_apply, addPoint_apply, addPoint_apply, ofMul_div]

theorem exists_boundary (κ : kottwitzGroup a) :
    ∃ (t : Multiplicative (a.lattice K) →* ℂˣ) (z : cocycles (centreRep (centreAction a)) 1),
      toScDual a t = κ.val.val ∧ IsBoundary a t z := by
  obtain ⟨t, ht⟩ := exists_lift a κ.val.val
  obtain ⟨z, hz⟩ := exists_isBoundary a (t := t) (ht ▸ κ.val.property)
  exact ⟨t, z, ht, hz⟩

/-- Restriction to a local Galois group kills the class of the coboundary of a lift
when some lift is fixed by that group. -/
theorem map_eq_zero {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (d : P →ₜ* Γ) {t s : Multiplicative (a.lattice K) →* ℂˣ}
    {z : cocycles (centreRep (centreAction a)) 1} (hz : IsBoundary a t z)
    (hs : s ∈ fixedDual ((torusAction a).comp (d : P →* Γ))) (h : toScDual a s = toScDual a t) :
    (ProfiniteCohomology.map d (𝟙 (Rep.res (d : P →* Γ) (centreRep (centreAction a)))) 1).hom
      ((cohomologyπ _ 1).hom z) = 0 := by
  rw [map_cohomologyπ, cohomologyπ_one_eq_zero_iff]
  have h' : toScDual a t = toScDual a s := h.symm
  refine ⟨descend a _ (sub_coroot a h'), fun g => ?_⟩
  have hfix : torusAct a (d g) (addPoint a s) = addPoint a s := by
    apply LinearMap.ext
    intro x
    rw [torusAct_apply, addPoint_apply, addPoint_apply]
    have := hs g⁻¹ x
    rw [MonoidHom.comp_apply, map_inv] at this
    exact congrArg Additive.ofMul this
  have key : ev z (d g) = centreAct a (d g) (descend a _ (sub_coroot a h')) -
      descend a _ (sub_coroot a h') := by
    apply incl_injective a
    rw [hz, map_sub, incl_centreAct, incl_descend, map_sub, hfix]
    abel
  exact (ev_cocyclesMap d (𝟙 _) z g).trans key

/-- The class of the coboundary of a lift lies in the localization kernel. -/
theorem mem_kerOne {t : Multiplicative (a.lattice K) →* ℂˣ}
    {z : cocycles (centreRep (centreAction a)) 1} (κ : kottwitzGroup a)
    (ht : toScDual a t = κ.val.val) (hz : IsBoundary a t z) :
    (cohomologyπ _ 1).hom z ∈ kerOne (centreAction a) (centreAction_open a) := by
  have hκ : κ.val ∈ kottwitzGroup a := κ.property
  obtain ⟨hfin, hinf⟩ := Subgroup.mem_inf.mp hκ
  apply (mem_absoluteSha _ _).mpr
  refine ⟨fun v => ?_, fun w hw => ?_⟩
  · obtain ⟨s, hs, hst⟩ :=
      Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp hfin v))
    exact map_eq_zero a (decompositionHom _ ((PlaceEmbeddings.standard F).finite v)) hz hs
      (hst.trans ht.symm)
  · obtain ⟨s, hs, hst⟩ :=
      Subgroup.mem_map.mp (Subgroup.mem_comap.mp (Subgroup.mem_iInf.mp hinf ⟨w, hw⟩))
    exact map_eq_zero a (decompositionHom _ ((PlaceEmbeddings.standard F).infinite w)) hz hs
      (hst.trans ht.symm)

/-- The connecting class of an element of the Kottwitz group. -/
def boundaryClass (κ : kottwitzGroup a) : CentreSha a :=
  ⟨(cohomologyπ _ 1).hom (exists_boundary a κ).choose_spec.choose,
    mem_kerOne a κ (exists_boundary a κ).choose_spec.choose_spec.1
      (exists_boundary a κ).choose_spec.choose_spec.2⟩

theorem boundaryClass_eq {κ : kottwitzGroup a} {t : Multiplicative (a.lattice K) →* ℂˣ}
    {z : cocycles (centreRep (centreAction a)) 1} (ht : toScDual a t = κ.val.val)
    (hz : IsBoundary a t z) : (boundaryClass a κ).val = (cohomologyπ _ 1).hom z :=
  class_eq a (exists_boundary a κ).choose_spec.choose_spec.2 hz
    ((exists_boundary a κ).choose_spec.choose_spec.1.trans ht.symm)

/-- The connecting homomorphism. -/
def boundary : kottwitzGroup a →* Multiplicative (CentreSha a) where
  toFun κ := ofAdd (boundaryClass a κ)
  map_one' := by
    have hz : IsBoundary a 1 0 := fun σ => by
      rw [ev_zero, map_zero, addPoint_one, map_zero, sub_zero]
    rw [← ofAdd_zero]
    congr 1
    apply Subtype.ext
    rw [boundaryClass_eq a (κ := 1) (map_one _) hz, map_zero]
    rfl
  map_mul' κ η := by
    obtain ⟨t, z, ht, hz⟩ := exists_boundary a κ
    obtain ⟨s, w, hs, hw⟩ := exists_boundary a η
    have h : IsBoundary a (t * s) (z + w) := fun σ => by
      rw [ev_add, map_add, hz, hw, addPoint_mul, map_add]
      abel
    rw [← ofAdd_add]
    congr 1
    apply Subtype.ext
    rw [boundaryClass_eq a (κ := κ * η) (by rw [map_mul, ht, hs]; rfl) h, map_add,
      ← boundaryClass_eq a ht hz, ← boundaryClass_eq a hs hw]
    rfl

theorem boundary_toAdd (κ : kottwitzGroup a) : (boundary a κ).toAdd = boundaryClass a κ := rfl

/-- The boundary is characterized by the coboundary formula of a lift. -/
theorem boundary_iff (κ : kottwitzGroup a) (c : CentreSha a) :
    (boundary a κ).toAdd = c ↔ HasKottwitzBoundary a κ c := by
  rw [boundary_toAdd]
  constructor
  · rintro rfl
    obtain ⟨ht, hz⟩ := (exists_boundary a κ).choose_spec.choose_spec
    exact ⟨_, (exists_boundary a κ).choose_spec.choose, ht, rfl,
      fun σ x => (isBoundary_iff a _ _).mp hz σ x⟩
  · rintro ⟨t, z, ht, hc, hz⟩
    apply Subtype.ext
    rw [boundaryClass_eq a ht ((isBoundary_iff a t z).mpr hz)]
    exact hc

omit [NumberField F] in
/-- A point of the dual torus fixed by the Galois group. -/
theorem torusAct_fixed {s : Multiplicative (a.lattice K) →* ℂˣ} (hs : s ∈ fixedDual (torusAction a))
    (σ : Γ) : torusAct a σ (addPoint a s) = addPoint a s := by
  apply LinearMap.ext
  intro x
  rw [torusAct_apply, addPoint_apply, addPoint_apply]
  exact congrArg Additive.ofMul (hs σ⁻¹ x)

/-- Exactness at the Kottwitz group. -/
theorem range_eq_ker : (torusToKottwitz a).range = (boundary a).ker := by
  ext κ
  rw [MonoidHom.mem_range, MonoidHom.mem_ker]
  constructor
  · rintro ⟨s, rfl⟩
    have hz : IsBoundary a s.val 0 := fun σ => by
      rw [ev_zero, map_zero, torusAct_fixed a s.property, sub_self]
    rw [← ofAdd_zero]
    change ofAdd (boundaryClass a _) = ofAdd 0
    congr 1
    apply Subtype.ext
    rw [boundaryClass_eq a (κ := torusToKottwitz a s) rfl hz, map_zero]
    rfl
  · intro h
    obtain ⟨t, z, ht, hz⟩ := exists_boundary a κ
    have h0 : (cohomologyπ _ 1).hom z = 0 := by
      rw [← boundaryClass_eq a ht hz]
      have h1 : boundaryClass a κ = 0 := congrArg toAdd h
      rw [h1]
      rfl
    obtain ⟨w, hw⟩ : ∃ w : CentrePoints a, ∀ σ : Γ, ev z σ = centreAct a σ w - w :=
      (cohomologyπ_one_eq_zero_iff _ z).mp h0
    obtain ⟨f, hfdef⟩ : ∃ f : TorusPoints a, f = addPoint a t - incl a w := ⟨_, rfl⟩
    have hf (σ : Γ) : torusAct a σ f = f := by
      have e1 := hz σ
      rw [hw σ, map_sub, incl_centreAct] at e1
      rw [hfdef, map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact e1.symm
    have hs : mulPoint a f ∈ fixedDual (torusAction a) := fun σ x => by
      have := LinearMap.congr_fun (hf σ⁻¹) x
      rw [torusAct_apply, inv_inv] at this
      exact congrArg Additive.toMul this
    refine ⟨⟨mulPoint a f, hs⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change toScDual a (mulPoint a f) = κ.val.val
    rw [← ht]
    apply MonoidHom.ext
    intro y
    change (f (a.corootMap K (toAdd y))).toMul = t (ofAdd (a.corootMap K (toAdd y)))
    rw [hfdef, LinearMap.sub_apply, incl_coroot, sub_zero, addPoint_apply, toMul_ofMul]

/-- Cocycles pushed to the dual torus, evaluated. -/
theorem ev_centreToTorus (z : cocycles (centreRep (centreAction a)) 1) (g : Γ) :
    ev ((cocyclesMap (A := centreRep (centreAction a)) (B := centreRep (torusAction a))
      (ContinuousMonoidHom.id Γ) (centreToTorusRep a) 1).hom z) g = incl a (ev z g) :=
  ev_cocyclesMap (A := centreRep (centreAction a)) (B := centreRep (torusAction a))
    (ContinuousMonoidHom.id Γ) (centreToTorusRep a) z g

/-- The image of the boundary is killed by the inclusion of the dual centre. -/
theorem centreToTorusSha_boundaryClass (κ : kottwitzGroup a) :
    centreToTorusSha a (boundaryClass a κ) = 0 := by
  obtain ⟨t, z, ht, hz⟩ := exists_boundary a κ
  apply Subtype.ext
  change (coeffMap (centreToTorusRep a) 1).hom (boundaryClass a κ).val = 0
  rw [boundaryClass_eq a ht hz, coeffMap_eq, map_cohomologyπ, cohomologyπ_one_eq_zero_iff]
  exact ⟨addPoint a t, fun g => (ev_centreToTorus a z g).trans (hz g)⟩

/-- Local liftability of the restriction of a point whose coboundary is locally trivial. -/
theorem mem_liftableAt {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (d : P →ₜ* Γ) {z : cocycles (centreRep (centreAction a)) 1} {f : TorusPoints a}
    (hf : ∀ g : Γ, incl a (ev z g) = torusAct a g f - f)
    (hfix : toScDual a (mulPoint a f) ∈ fixedDual (scAction a))
    (hz : (ProfiniteCohomology.map d (𝟙 (Rep.res (d : P →* Γ) (centreRep (centreAction a)))) 1).hom
      ((cohomologyπ _ 1).hom z) = 0) :
    (⟨toScDual a (mulPoint a f), hfix⟩ : fixedDual (scAction a)) ∈ liftableAt a (d : P →* Γ) := by
  rw [map_cohomologyπ, cohomologyπ_one_eq_zero_iff] at hz
  obtain ⟨w, hw⟩ : ∃ w : CentrePoints a, ∀ g : P,
      ev ((cocyclesMap d (𝟙 _) 1).hom z) g = centreAct a (d g) w - w := hz
  refine Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨mulPoint a (f - incl a w), ?_, ?_⟩)
  · intro g x
    have hd : d g⁻¹ = (d g)⁻¹ := map_inv d g
    have e2 : ev z (d g⁻¹) = centreAct a (d g⁻¹) w - w :=
      (ev_cocyclesMap d (𝟙 _) z g⁻¹).symm.trans (hw g⁻¹)
    rw [hd] at e2
    have e1 := hf (d g)⁻¹
    rw [e2, map_sub, incl_centreAct] at e1
    have e3 : torusAct a (d g)⁻¹ (f - incl a w) = f - incl a w := by
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact e1.symm
    have := LinearMap.congr_fun e3 x
    rw [torusAct_apply, inv_inv] at this
    exact congrArg Additive.toMul this
  · apply MonoidHom.ext
    intro y
    change ((f - incl a w) (a.corootMap K (toAdd y))).toMul = (f (a.corootMap K (toAdd y))).toMul
    rw [LinearMap.sub_apply, incl_coroot, sub_zero]

/-- Exactness at the localization kernel of the dual centre. -/
theorem centreToTorusSha_eq_zero_iff (c : CentreSha a) :
    centreToTorusSha a c = 0 ↔ ∃ κ, (boundary a κ).toAdd = c := by
  constructor
  · intro hc
    obtain ⟨z, hz⟩ : ∃ z, (cohomologyπ (centreRep (centreAction a)) 1).hom z = c.val :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance c.val
    have h1 : (coeffMap (centreToTorusRep a) 1).hom c.val = 0 := congrArg Subtype.val hc
    rw [← hz, coeffMap_eq, map_cohomologyπ, cohomologyπ_one_eq_zero_iff] at h1
    obtain ⟨f, hf⟩ : ∃ f : TorusPoints a, ∀ g : Γ, incl a (ev z g) = torusAct a g f - f := by
      obtain ⟨f, hf⟩ := h1
      exact ⟨f, fun g => (ev_centreToTorus a z g).symm.trans (hf g)⟩
    have hfix : toScDual a (mulPoint a f) ∈ fixedDual (scAction a) := fun σ y => by
      have := LinearMap.congr_fun (hf σ⁻¹) (a.corootMap K y)
      rw [incl_coroot, LinearMap.sub_apply, torusAct_apply, inv_inv, eq_comm, sub_eq_zero] at this
      erw [a.corootMap_galois] at this
      exact congrArg Additive.toMul this
    obtain ⟨hfin, hinf⟩ := (mem_absoluteSha _ _).mp c.property
    rw [← hz] at hfin hinf
    have hmem : (⟨toScDual a (mulPoint a f), hfix⟩ : fixedDual (scAction a)) ∈ kottwitzGroup a :=
      Subgroup.mem_inf.mpr ⟨Subgroup.mem_iInf.mpr fun v =>
        mem_liftableAt a (decompositionHom _ ((PlaceEmbeddings.standard F).finite v)) hf hfix
          (hfin v),
        Subgroup.mem_iInf.mpr fun w =>
          mem_liftableAt a (decompositionHom _ ((PlaceEmbeddings.standard F).infinite w.1)) hf
            hfix (hinf w.1 w.2)⟩
    let κ : kottwitzGroup a := ⟨⟨toScDual a (mulPoint a f), hfix⟩, hmem⟩
    refine ⟨κ, ?_⟩
    apply Subtype.ext
    rw [boundary_toAdd, boundaryClass_eq a (κ := κ) (t := mulPoint a f) rfl (fun σ => hf σ), hz]
  · rintro ⟨κ, rfl⟩
    rw [boundary_toAdd]
    exact centreToTorusSha_boundaryClass a κ

end Boundary

section Counting

theorem card_eq_range_mul_ker {A B : Type} [Group A] [Group B] (f : A →* B) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

theorem card_eq_range_mul_ker_add {A B : Type} [AddGroup A] [AddGroup B] (f : A →+ B) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

theorem cast_card_ne_zero (α : Type) [Finite α] [Nonempty α] : (Nat.card α : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

end Counting

end KottwitzBoundaryProof

open KottwitzBoundaryProof

/-- The remaining exactness assertions and the count in Kottwitz (1986), p. 395. -/
theorem kottwitzBoundary : KottwitzBoundaryStatement := by
  intro F _ _ G a ha
  have : Module.Finite ℤ (a.lattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).finite_cocharacterLattice
  have : Module.Finite ℤ (a.atChoice (AlgebraicClosure F)) := a.atChoice_finite _
  have hZ : Finite (CentreSha a) := (kerOneFacts (centreAction a) (centreAction_open a)).1
  have hT : Finite (TorusSha a) := (kerOneFacts (torusAction a) (torusAction_open a)).1
  refine ⟨hZ, hT, ⟨boundary a, boundary_iff a, range_eq_ker a,
    centreToTorusSha_eq_zero_iff a⟩, ?_⟩
  obtain ⟨-, -, hKt, hcZ, hcT, i, p, -, hp, hi, hip⟩ := kottwitzGroup_exact a ha
  have hrange : p.range = (torusToKottwitz a).range := by
    ext κ
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, component (torusAction a) t = x := QuotientGroup.mk'_surjective _ x
      exact ⟨t, (hp t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨component (torusAction a) t, hp t⟩
  have hδ : Nat.card (boundary a).range = Nat.card (centreToTorusSha a).ker := by
    refine Nat.card_congr (Equiv.subtypeEquiv Multiplicative.toAdd fun x => ?_)
    rw [MonoidHom.mem_range, AddMonoidHom.mem_ker, centreToTorusSha_eq_zero_iff]
    exact exists_congr fun κ => Multiplicative.toAdd.apply_eq_iff_eq.symm
  have e1 : Nat.card (Components (torusAction a)) =
      Nat.card (boundary a).ker * Nat.card (Components (centreAction a)) := by
    rw [card_eq_range_mul_ker p, ← hip, hrange, range_eq_ker,
      ← Nat.card_congr (MonoidHom.ofInjective hi).toEquiv]
  have e2 : Nat.card (kottwitzGroup a) =
      Nat.card (centreToTorusSha a).ker * Nat.card (boundary a).ker := by
    rw [card_eq_range_mul_ker (boundary a), hδ]
  have e3 : Nat.card (CentreSha a) =
      Nat.card (centreToTorusSha a).range * Nat.card (centreToTorusSha a).ker :=
    card_eq_range_mul_ker_add _
  have e4 : Nat.card (TorusSha a) = Nat.card (TorusSha a ⧸ (centreToTorusSha a).range) *
      Nat.card (centreToTorusSha a).range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup _
  have h1 := cast_card_ne_zero (centreToTorusSha a).ker
  have h2 := cast_card_ne_zero (boundary a).ker
  have h3 := cast_card_ne_zero (centreToTorusSha a).range
  have h4 := cast_card_ne_zero (Components (centreAction a))
  unfold tauOne
  rw [e1, e2, show Nat.card (kerOne (centreAction a) (centreAction_open a)) =
      Nat.card (CentreSha a) from rfl, show Nat.card (kerOne (torusAction a) (torusAction_open a)) =
      Nat.card (TorusSha a) from rfl, e3, e4]
  push_cast
  rw [div_div_div_eq, div_eq_div_iff (mul_ne_zero h1 h2)
    (mul_ne_zero (mul_ne_zero h3 h1) (mul_ne_zero h2 h4))]
  ring

end Langlands.Stabilization.Elliptic
