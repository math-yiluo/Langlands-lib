import Langlands.Stabilization.Coefficient.Centre
import Langlands.Cohomology.Profinite.CrossedHomomorphisms
import Langlands.Galois.FrobeniusDensity
import Langlands.Cohomology.GroupHomologyCharacterDuality

/-! # The localization kernel of a dual torus at a finite Galois level -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.KerOneFiniteLevel

open CategoryTheory Galois GaloisCohomology GaloisRepresentation ProfiniteCohomology
open Coefficient NumberField IsDedekindDomain

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

local notation "Γ" => Gal(AlgebraicClosure F/F)

section Detection

/-- The value of a degree-one cocycle at a group element. -/
abbrev val {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep.{0} ℤ G) [IsSmoothRep A] (c : cocycles A 1) (g : G) : A :=
  cochainOf A (cocycleι A 1 c) (fun _ => g)

theorem val_mul {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep.{0} ℤ G) [IsSmoothRep A] (c : cocycles A 1) (g h : G) :
    val A c (g * h) = val A c g + A.ρ g (val A c h) := by
  apply (cochains_d_one_eq_zero_iff A (cocycleι A 1 c)).mp _ g h
  exact congrArg (fun φ => φ.hom c) ((cochains A).iCycles_d 1 2)

/-- Local triviality at a finite place gives a coboundary equation at each conjugate of a
geometric Frobenius. This is the argument of `Coefficient.kerOneFacts`. -/
private theorem frobenius_coboundary (A : Rep.{0} ℤ Γ) [IsSmoothRep A]
    (c : cocycles A 1)
    (hc : cohomologyπ A 1 c ∈ absoluteSha (PlaceEmbeddings.standard F) A 1)
    (v : Global.FinitePlace F) (t : Field.absoluteGaloisGroup F) :
    let g : Γ := t * globalGeometricFrobenius v * t⁻¹
    ∃ b, val A c g = A.ρ g b - b := by
  let Kv := v.adicCompletion F
  let ι := (PlaceEmbeddings.standard F).finite v
  let s : Γ := t
  let ι' := ι.comp (s⁻¹ : Γ).toAlgHom
  let φ := decompositionHom Kv ι'
  let D := Rep.res φ.toMonoidHom A
  have : IsSmoothRep D := by
    dsimp [D]
    infer_instance
  have hx : (localCohomologyMap Kv ι' A 1).hom (cohomologyπ A 1 c) = 0 :=
    (localCohomologyMap_apply_eq_zero_iff ι ι' A 1 _).mpr (((mem_absoluteSha _ _).mp hc).1 v)
  have hz : cohomologyπ D 1 (cocyclesMap φ (𝟙 D) 1 c) = 0 :=
    (map_cohomologyπ φ (𝟙 D) c).symm.trans hx
  obtain ⟨b, hb⟩ := (cohomologyπ_one_eq_zero_iff D _).mp hz
  let u : Gal(AlgebraicClosure Kv/Kv) := geometricFrobeniusLift v
  have h := hb u
  change cochainOf D (cocycleι D 1 (cocyclesMap φ (𝟙 D) 1 c))
    (fun _ => u) = _ at h
  rw [cochainOf_cocycleι_cocyclesMap] at h
  change cochainOf A (cocycleι A 1 c) (fun _ => φ u) =
    A.ρ (φ u) b - b at h
  have hφ : φ u = t * globalGeometricFrobenius v * t⁻¹ := by
    refine (decompositionHom_comp ι s⁻¹ u).trans ?_
    rw [inv_inv, PlaceEmbeddings.decompositionHom_standard_finite v u]
    rfl
  rw [hφ] at h
  exact ⟨b, h⟩

/-- Intersect the open coset of `g` with the open fibre of a locally constant function. -/
private theorem exists_frobenius_in_fibre {B : Type} (a : Γ → B) (ha : IsLocallyConstant a)
    (H : Subgroup Γ) (ho : IsOpen (H : Set Γ)) (g : Γ) :
    ∃ (v : Global.FinitePlace F) (t : Field.absoluteGaloisGroup F),
      let s : Γ := t * globalGeometricFrobenius v * t⁻¹
      g⁻¹ * s ∈ H ∧ a s = a g := by
  let U := {s : Γ | g⁻¹ * s ∈ H} ∩ {s : Γ | a s = a g}
  have hU : IsOpen U :=
    (ho.preimage (f := fun s : Γ => g⁻¹ * s) (continuous_const.mul continuous_id)).inter
      (ha.isOpen_fiber (a g))
  have hg : g ∈ U := ⟨by change g⁻¹ * g ∈ H; rw [inv_mul_cancel]; exact H.one_mem, rfl⟩
  obtain ⟨s, hs, v, _, _, t, ht⟩ :=
    (dense_conjugates_globalGeometricFrobenius_degreeOne (K := F) ∅).inter_open_nonempty U hU ⟨g, hg⟩
  subst s
  exact ⟨v, t, hs⟩

/-- A class vanishing at every finite place has a representative whose value at every
element is a coboundary, with a witness depending on the element. -/
theorem pointwise_coboundary (A : Rep.{0} ℤ Γ) [IsSmoothRep A]
    (H : Subgroup Γ) (ho : IsOpen (H : Set Γ))
    (hH : H ≤ A.ρ.ker) (c : cocycles A 1)
    (hc : cohomologyπ A 1 c ∈ absoluteSha (PlaceEmbeddings.standard F) A 1) (g : Γ) :
    ∃ b, val A c g = A.ρ g b - b := by
  have ha : IsLocallyConstant (val A c) :=
    (isLocallyConstant_cochainOf (cocycleι A 1 c)).comp_continuous
      (continuous_pi fun _ => continuous_id)
  obtain ⟨v, t, hs, he⟩ := exists_frobenius_in_fibre (val A c) ha H ho g
  obtain ⟨b, hb⟩ := frobenius_coboundary A c hc v t
  let s : Γ := t * globalGeometricFrobenius v * t⁻¹
  have hσ : A.ρ g = A.ρ s := by
    have h : A.ρ (g⁻¹ * s) = 1 := hH hs
    calc
      A.ρ g = A.ρ g * A.ρ (g⁻¹ * s) := by rw [h, mul_one]
      _ = _ := by rw [← map_mul, mul_inv_cancel_left]
  refine ⟨b, ?_⟩
  rw [hσ]
  exact he.symm.trans hb

/-- Such a representative vanishes on a subgroup acting trivially. -/
theorem val_eq_zero_of_mem (A : Rep.{0} ℤ Γ) [IsSmoothRep A]
    (H : Subgroup Γ) (ho : IsOpen (H : Set Γ))
    (hH : H ≤ A.ρ.ker) (c : cocycles A 1)
    (hc : cohomologyπ A 1 c ∈ absoluteSha (PlaceEmbeddings.standard F) A 1) {g : Γ}
    (hg : g ∈ H) : val A c g = 0 := by
  obtain ⟨b, hb⟩ := pointwise_coboundary A H ho hH c hc g
  rw [hb, hH hg, Module.End.one_apply, sub_self]

end Detection

section Values

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} ℤ G) [IsSmoothRep A]

theorem cocycles_ext {c c' : cocycles A 1} (h : ∀ g, val A c g = val A c' g) : c = c' := by
  apply cocycleι_injective
  apply Subtype.ext
  funext v
  have hv : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hv]
  exact h (v 0)

theorem val_zero (g : G) : val A 0 g = 0 := by
  simp only [val, map_zero]
  rfl

theorem val_add (c c' : cocycles A 1) (g : G) : val A (c + c') g = val A c g + val A c' g := by
  simp only [val, map_add]
  rfl

/-- The degree-one cocycle with given locally constant crossed-homomorphism values. -/
def toCocycle (f : G → A) (hf : IsLocallyConstant f) (hmul : ∀ g h, f (g * h) = f g + A.ρ g (f h)) :
    cocycles A 1 :=
  (exists_cocycles_one_of_crossedHom A f hf hmul).choose

@[simp] theorem val_toCocycle (f : G → A) (hf : IsLocallyConstant f)
    (hmul : ∀ g h, f (g * h) = f g + A.ρ g (f h)) (g : G) :
    val A (toCocycle A f hf hmul) g = f g :=
  (exists_cocycles_one_of_crossedHom A f hf hmul).choose_spec g

/-- Vanishing of the restriction along a continuous homomorphism. -/
theorem map_cohomologyπ_eq_zero_iff {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (φ : H →ₜ* G) (c : cocycles A 1) :
    (map φ (𝟙 (Rep.res (φ : H →* G) A)) 1).hom (cohomologyπ A 1 c) = 0 ↔
      ∃ b, ∀ τ, val A c (φ τ) = A.ρ (φ τ) b - b := by
  let D := Rep.res (φ : H →* G) A
  have : IsSmoothRep D := by
    dsimp [D]
    infer_instance
  change (map φ (𝟙 D) 1).hom (cohomologyπ A 1 c) = 0 ↔ _
  rw [show (map φ (𝟙 D) 1).hom (cohomologyπ A 1 c) = cohomologyπ D 1 (cocyclesMap φ (𝟙 D) 1 c)
    from map_cohomologyπ φ (𝟙 D) c, cohomologyπ_one_eq_zero_iff]
  refine exists_congr fun b => forall_congr' fun τ => ?_
  have h := congrFun (cochainOf_cocycleι_cocyclesMap φ (𝟙 D) c) (fun _ => τ)
  change cochainOf D (cocycleι D 1 (cocyclesMap φ (𝟙 D) 1 c)) (fun _ => τ) = _ ↔ _
  rw [h]
  rfl

end Values

section FiniteLevel

variable (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]

/-- Restriction of automorphisms of `F̄` to `E`. -/
abbrev res : Γ →* Gal(E/F) := AlgEquiv.restrictNormalHom E

omit [NumberField E] in
theorem res_surjective : Function.Surjective (res (F := F) E) :=
  AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure F)

theorem isOpen_ker_res : IsOpen ((res (F := F) E).ker : Set Γ) := by
  rw [AlgEquiv.ker_restrictNormalHom]
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have : FiniteDimensional F (IsScalarTower.toAlgHom F E (AlgebraicClosure F)).fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField
      (IsScalarTower.toAlgHom F E (AlgebraicClosure F))).toLinearEquiv
  exact IntermediateField.fixingSubgroup_isOpen _

theorem isLocallyConstant_comp_res {B : Type} (f : Gal(E/F) → B) :
    IsLocallyConstant (fun σ : Γ => f (res E σ)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro b
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  refine ⟨{τ : Γ | σ⁻¹ * τ ∈ (res (F := F) E).ker}, ?_,
    (isOpen_ker_res E).preimage (continuous_const.mul continuous_id), ?_⟩
  · intro τ hτ
    change f (res E τ) = b
    have h : res E τ = res E σ := by
      have h1 : res E (σ⁻¹ * τ) = 1 := hτ
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      exact h1.symm
    rw [h]
    exact hσ
  · change σ⁻¹ * σ ∈ (res (F := F) E).ker
    rw [inv_mul_cancel]
    exact (res (F := F) E).ker.one_mem

/-- The decomposition subgroup of `Gal(E/F)` at a finite or real place. -/
def decomp : ShaPlace F → Subgroup Gal(E/F)
  | .inl v => ((res E).comp (decompositionHom (v.adicCompletion F)
      ((PlaceEmbeddings.standard F).finite v)).toMonoidHom).range
  | .inr w => ((res E).comp (decompositionHom w.1.Completion
      ((PlaceEmbeddings.standard F).infinite w.1)).toMonoidHom).range

end FiniteLevel

section Comparison

local notation "Dℂ" => Additive ℂˣ

section Lin

variable {M : Type} [AddCommGroup M] (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)

/-- An element of the dual-torus representation as a character map. -/
def asLin (x : centreRep ρ) : M →ₗ[ℤ] Dℂ := x

/-- A character map as an element of the dual-torus representation. -/
def ofLin (f : M →ₗ[ℤ] Dℂ) : centreRep ρ := f

omit [NumberField F] in
@[simp] theorem asLin_ofLin (f : M →ₗ[ℤ] Dℂ) : asLin ρ (ofLin ρ f) = f := rfl

omit [NumberField F] in
@[simp] theorem ofLin_asLin (x : centreRep ρ) : ofLin ρ (asLin ρ x) = x := rfl

omit [NumberField F] in
theorem asLin_injective : Function.Injective (asLin ρ) := fun _ _ h => h

omit [NumberField F] in
@[simp] theorem asLin_add (x y : centreRep ρ) : asLin ρ (x + y) = asLin ρ x + asLin ρ y := rfl

omit [NumberField F] in
@[simp] theorem asLin_sub (x y : centreRep ρ) : asLin ρ (x - y) = asLin ρ x - asLin ρ y := rfl

omit [NumberField F] in
@[simp] theorem asLin_zero : asLin ρ 0 = 0 := rfl

omit [NumberField F] in
theorem asLin_act (σ : Γ) (x : centreRep ρ) (m : M) :
    asLin ρ ((centreRep ρ).ρ σ x) m = asLin ρ x (ρ σ⁻¹ m) := rfl

end Lin

variable {E : Type} [Field E] [NumberField E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)] [IsGalois F E]
  {M : Type} [AddCommGroup M] {ρ : Representation ℤ Gal(AlgebraicClosure F/F) M}
  {k : Type} [CommRing k] {X : Rep.{0} k Gal(E/F)} {e : X ≃+ M}

omit [NumberField F] [NumberField E] in
theorem e_symm_act (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (σ : Γ) (m : M) :
    e.symm (ρ σ m) = X.ρ (res E σ) (e.symm m) := by
  apply e.injective
  rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

variable (ρ e) in
/-- The crossed homomorphism of `Γ` inflated from one of `Gal(E/F)`. -/
def inflateFun (z : CharacterDuality.cocycles X Dℂ) (σ : Γ) : centreRep ρ :=
  ofLin ρ ((z.1 (res E σ)).comp e.symm.toAddMonoidHom).toIntLinearMap

omit [NumberField F] [NumberField E] in
variable (ρ e) in
@[simp] theorem inflateFun_apply (z : CharacterDuality.cocycles X Dℂ) (σ : Γ) (m : M) :
    asLin ρ (inflateFun ρ e z σ) m = z.1 (res E σ) (e.symm m) := rfl

omit [NumberField F] [NumberField E] in
theorem inflateFun_mul (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x))
    (z : CharacterDuality.cocycles X Dℂ) (σ τ : Γ) :
    inflateFun ρ e z (σ * τ) = inflateFun ρ e z σ + (centreRep ρ).ρ σ (inflateFun ρ e z τ) := by
  apply asLin_injective
  apply LinearMap.ext
  intro m
  rw [asLin_add, LinearMap.add_apply, asLin_act, inflateFun_apply, inflateFun_apply,
    inflateFun_apply, map_mul, (CharacterDuality.mem_cocycles_iff X Dℂ z.1).1 z.2,
    e_symm_act he, show (res E) σ⁻¹ = ((res E) σ)⁻¹ from map_inv _ σ]

/-- The inflated degree-one cocycle. -/
def inflateCocycle (hρ : IsOpen (ρ.ker : Set Γ)) (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x))
    (z : CharacterDuality.cocycles X Dℂ) :
    @cocycles ℤ Γ _ _ _ _ (centreRep ρ) (centreRep_smooth ρ hρ) 1 :=
  letI := centreRep_smooth ρ hρ
  toCocycle (centreRep ρ) (inflateFun ρ e z) (isLocallyConstant_comp_res E
    (fun g => ofLin ρ ((z.1 g).comp e.symm.toAddMonoidHom).toIntLinearMap)) (inflateFun_mul he z)

theorem val_inflateCocycle (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (z : CharacterDuality.cocycles X Dℂ) (σ : Γ) :
    @val Γ _ _ _ (centreRep ρ) (centreRep_smooth ρ hρ) (inflateCocycle hρ he z) σ =
      inflateFun ρ e z σ := by
  let := centreRep_smooth ρ hρ
  exact val_toCocycle _ _ _ _ σ

/-- Inflation of crossed homomorphisms to classes of the absolute Galois group. -/
def inflateHom (hρ : IsOpen (ρ.ker : Set Γ)) (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) :
    CharacterDuality.cocycles X Dℂ →+
      @cohomology ℤ Γ _ _ _ _ (centreRep ρ) (centreRep_smooth ρ hρ) 1 :=
  letI := centreRep_smooth ρ hρ
  { toFun := fun z => cohomologyπ (centreRep ρ) 1 (inflateCocycle hρ he z)
    map_zero' := by
      rw [show inflateCocycle hρ he 0 = 0 from cocycles_ext _ fun σ => by
        rw [val_inflateCocycle, val_zero]
        rfl]
      exact map_zero _
    map_add' := fun z w => by
      rw [show inflateCocycle hρ he (z + w) = inflateCocycle hρ he z + inflateCocycle hρ he w from
        cocycles_ext _ fun σ => by
          rw [val_add, val_inflateCocycle, val_inflateCocycle, val_inflateCocycle]
          rfl]
      exact map_add _ _ _ }

theorem inflateHom_coboundaries (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) :
    CharacterDuality.coboundaries X Dℂ ≤ (inflateHom hρ he).ker := by
  let := centreRep_smooth ρ hρ
  rintro z ⟨χ, hχ⟩
  have hz : z.1 = CharacterDuality.coboundary X Dℂ χ := hχ.symm
  rw [AddMonoidHom.mem_ker]
  change cohomologyπ (centreRep ρ) 1 (inflateCocycle hρ he z) = 0
  rw [cohomologyπ_one_eq_zero_iff]
  refine ⟨ofLin ρ (χ.comp e.symm.toAddMonoidHom).toIntLinearMap, fun σ => ?_⟩
  change val (centreRep ρ) (inflateCocycle hρ he z) σ = _
  rw [val_inflateCocycle]
  apply asLin_injective
  apply LinearMap.ext
  intro m
  rw [asLin_sub, LinearMap.sub_apply, asLin_act, inflateFun_apply, hz,
    CharacterDuality.coboundary_apply, asLin_ofLin]
  change _ = χ (e.symm (ρ σ⁻¹ m)) - χ (e.symm m)
  rw [e_symm_act he, show (res E) σ⁻¹ = ((res E) σ)⁻¹ from map_inv _ σ]

/-- Inflation of classes. -/
def inflateH1 (hρ : IsOpen (ρ.ker : Set Γ)) (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) :
    CharacterDuality.DualH1 X Dℂ →+
      @cohomology ℤ Γ _ _ _ _ (centreRep ρ) (centreRep_smooth ρ hρ) 1 :=
  QuotientAddGroup.lift _ (inflateHom hρ he) (inflateHom_coboundaries hρ he)

theorem inflateH1_mk (hρ : IsOpen (ρ.ker : Set Γ)) (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x))
    (z : CharacterDuality.cocycles X Dℂ) :
    inflateH1 hρ he (QuotientAddGroup.mk z) =
      @cohomologyπ ℤ Γ _ _ _ _ (centreRep ρ) (centreRep_smooth ρ hρ) 1 (inflateCocycle hρ he z) :=
  rfl

theorem inflateH1_injective (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) : Function.Injective (inflateH1 hρ he) := by
  let := centreRep_smooth ρ hρ
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro c hc
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [AddMonoidHom.mem_ker, inflateH1_mk] at hc
  rw [cohomologyπ_one_eq_zero_iff] at hc
  obtain ⟨a, ha⟩ := hc
  rw [AddSubgroup.mem_bot, CharacterDuality.mk_eq_zero_iff]
  refine ⟨(asLin ρ a).toAddMonoidHom.comp e.toAddMonoidHom, ?_⟩
  funext g
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨σ, rfl⟩ := res_surjective E g
  have h := LinearMap.congr_fun (congrArg (asLin ρ) (ha σ)) (e x)
  change asLin ρ (val (centreRep ρ) (inflateCocycle hρ he z) σ) (e x) = _ at h
  rw [val_inflateCocycle, inflateFun_apply, AddEquiv.symm_apply_apply, asLin_sub,
    LinearMap.sub_apply, asLin_act] at h
  rw [h, CharacterDuality.coboundary_apply]
  change _ = asLin ρ a (e (X.ρ ((res E) σ)⁻¹ x)) - asLin ρ a (e x)
  rw [← map_inv (res E) σ, he]

section Local

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (φ : H →ₜ* Gal(AlgebraicClosure F/F))

/-- Restricting an inflated class along `φ` gives zero when the finite-level crossed
homomorphism is a coboundary on the image of `φ`. -/
theorem local_zero_of_res (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (z : CharacterDuality.cocycles X Dℂ)
    (χ : X →+ Dℂ) (hχ : ∀ τ a, z.1 (res E (φ τ)) a = χ (X.ρ (res E (φ τ))⁻¹ a) - χ a) :
    letI := centreRep_smooth ρ hρ
    (map φ (𝟙 (Rep.res (φ : H →* Γ) (centreRep ρ))) 1).hom
      (inflateH1 hρ he (QuotientAddGroup.mk z)) = 0 := by
  let := centreRep_smooth ρ hρ
  rw [inflateH1_mk, map_cohomologyπ_eq_zero_iff]
  refine ⟨ofLin ρ (χ.comp e.symm.toAddMonoidHom).toIntLinearMap, fun τ => ?_⟩
  rw [val_inflateCocycle]
  apply asLin_injective
  apply LinearMap.ext
  intro m
  rw [asLin_sub, LinearMap.sub_apply, asLin_act, inflateFun_apply, hχ, asLin_ofLin]
  change _ = χ (e.symm (ρ (φ τ)⁻¹ m)) - χ (e.symm m)
  rw [e_symm_act he, show (res E) (φ τ)⁻¹ = ((res E) (φ τ))⁻¹ from map_inv _ _]

omit [IsTopologicalGroup H] in
/-- Conversely, a coboundary equation along `φ` for the values of an inflated cocycle gives
a coboundary equation for the finite-level crossed homomorphism. -/
theorem res_of_local (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (z : CharacterDuality.cocycles X Dℂ)
    (b : centreRep ρ) (τ : H)
    (hb : @val Γ _ _ _ (centreRep ρ) (centreRep_smooth ρ hρ) (inflateCocycle hρ he z) (φ τ) =
      (centreRep ρ).ρ (φ τ) b - b) (a : X) :
    z.1 (res E (φ τ)) a = ((asLin ρ b).toAddMonoidHom.comp e.toAddMonoidHom)
      (X.ρ (res E (φ τ))⁻¹ a) - ((asLin ρ b).toAddMonoidHom.comp e.toAddMonoidHom) a := by
  have h := LinearMap.congr_fun (congrArg (asLin ρ) hb) (e a)
  rw [val_inflateCocycle, inflateFun_apply, AddEquiv.symm_apply_apply, asLin_sub,
    LinearMap.sub_apply, asLin_act] at h
  rw [h]
  change _ = asLin ρ b (e (X.ρ ((res E) (φ τ))⁻¹ a)) - asLin ρ b (e a)
  rw [← map_inv (res E) (φ τ), he]

end Local

theorem localCohomologyMap_eq_map {Kv : Type} [Field Kv] [Algebra F Kv]
    (ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure Kv) (A : Rep.{0} ℤ Γ) [IsSmoothRep A] :
    localCohomologyMap Kv ι A 1 =
      map (decompositionHom Kv ι)
        (𝟙 (Rep.res (decompositionHom Kv ι : Gal(AlgebraicClosure Kv/Kv) →* Γ) A)) 1 := rfl

/-- Classes trivial on every decomposition subgroup inflate into the localization kernel. -/
theorem inflateH1_mem_kerOne (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (c : CharacterDuality.DualH1 X Dℂ)
    (hc : c ∈ CharacterDuality.sha X Dℂ (decomp E)) :
    inflateH1 hρ he c ∈ kerOne ρ hρ := by
  let := centreRep_smooth ρ hρ
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hloc : ∀ i, ∃ χ : X →+ Dℂ, ∀ h : decomp E i, ∀ a : X,
      z.1 h a = χ (X.ρ (h : Gal(E/F))⁻¹ a) - χ a := fun i =>
    (CharacterDuality.resH1_mk_eq_zero_iff X Dℂ (decomp E i) z).1
      ((AddSubgroup.mem_iInf.1 hc) i)
  change inflateH1 hρ he (QuotientAddGroup.mk z) ∈
    absoluteSha (PlaceEmbeddings.standard F) (centreRep ρ) 1
  rw [mem_absoluteSha]
  constructor
  · intro v
    obtain ⟨χ, hχ⟩ := hloc (.inl v)
    rw [localCohomologyMap_eq_map]
    exact local_zero_of_res _ hρ he z χ fun τ a => hχ ⟨_, τ, rfl⟩ a
  · intro w hw
    obtain ⟨χ, hχ⟩ := hloc (.inr ⟨w, hw⟩)
    rw [localCohomologyMap_eq_map]
    exact local_zero_of_res _ hρ he z χ fun τ a => hχ ⟨_, τ, rfl⟩ a

omit [NumberField F] [NumberField E] in
theorem ker_res_le_centre (hE : (res (F := F) E).ker ≤ ρ.ker) :
    (res (F := F) E).ker ≤ (centreRep ρ).ρ.ker := by
  intro σ hσ
  have h : ρ σ⁻¹ = 1 := ρ.ker.inv_mem (hE hσ)
  rw [MonoidHom.mem_ker]
  apply LinearMap.ext
  intro x
  apply asLin_injective
  apply LinearMap.ext
  intro m
  rw [asLin_act, h]
  rfl

/-- Every class of the localization kernel is inflated from a class trivial on every
decomposition subgroup. -/
theorem exists_of_mem_kerOne (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (hE : (res (F := F) E).ker ≤ ρ.ker)
    (x : @cohomology ℤ Γ _ _ _ _ (centreRep ρ) (centreRep_smooth ρ hρ) 1)
    (hx : x ∈ kerOne ρ hρ) :
    ∃ c ∈ CharacterDuality.sha X Dℂ (decomp E), inflateH1 hρ he c = x := by
  let := centreRep_smooth ρ hρ
  obtain ⟨c, rfl⟩ := cohomologyπ_surjective (centreRep ρ) 1 x
  have hx' : cohomologyπ (centreRep ρ) 1 c ∈ absoluteSha (PlaceEmbeddings.standard F) (centreRep ρ) 1 :=
    hx
  have hvan : ∀ σ ∈ (res (F := F) E).ker, val (centreRep ρ) c σ = 0 := fun σ hσ =>
    val_eq_zero_of_mem (centreRep ρ) _ (isOpen_ker_res E) (ker_res_le_centre hE) c hx' hσ
  have hdep : ∀ σ σ', res E σ = res E σ' → val (centreRep ρ) c σ = val (centreRep ρ) c σ' := by
    intro σ σ' h
    have hm : σ⁻¹ * σ' ∈ (res (F := F) E).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    calc
      val (centreRep ρ) c σ = val (centreRep ρ) c σ + (centreRep ρ).ρ σ (val (centreRep ρ) c (σ⁻¹ * σ')) := by
        rw [hvan _ hm, map_zero, add_zero]
      _ = val (centreRep ρ) c σ' := by rw [← val_mul, mul_inv_cancel_left]
  let lift := Function.surjInv (res_surjective (F := F) E)
  have hlift : ∀ g, res E (lift g) = g := Function.surjInv_eq (res_surjective (F := F) E)
  let z₀ : Gal(E/F) → X →+ Dℂ := fun g =>
    (asLin ρ (val (centreRep ρ) c (lift g))).toAddMonoidHom.comp e.toAddMonoidHom
  have hz₀ : z₀ ∈ CharacterDuality.cocycles X Dℂ := by
    rw [CharacterDuality.mem_cocycles_iff]
    intro g h a
    change asLin ρ (val (centreRep ρ) c (lift (g * h))) (e a) =
      asLin ρ (val (centreRep ρ) c (lift g)) (e a) +
        asLin ρ (val (centreRep ρ) c (lift h)) (e (X.ρ g⁻¹ a))
    rw [hdep (lift (g * h)) (lift g * lift h) (by rw [map_mul, hlift, hlift, hlift]), val_mul,
      asLin_add, LinearMap.add_apply, asLin_act]
    congr 2
    rw [← he, map_inv, hlift]
  let z : CharacterDuality.cocycles X Dℂ := ⟨z₀, hz₀⟩
  have hc : inflateCocycle hρ he z = c := by
    apply cocycles_ext
    intro σ
    rw [val_inflateCocycle]
    apply asLin_injective
    apply LinearMap.ext
    intro m
    rw [inflateFun_apply]
    change asLin ρ (val (centreRep ρ) c (lift (res E σ))) (e (e.symm m)) = _
    rw [AddEquiv.apply_symm_apply, hdep _ σ (hlift _)]
  refine ⟨QuotientAddGroup.mk z, ?_, by rw [inflateH1_mk, hc]⟩
  rw [CharacterDuality.sha, AddSubgroup.mem_iInf]
  have key : ∀ {Hv : Type} [Group Hv] [TopologicalSpace Hv] [IsTopologicalGroup Hv]
      (φ : Hv →ₜ* Γ), (map φ (𝟙 (Rep.res (φ : Hv →* Γ) (centreRep ρ))) 1).hom
        (cohomologyπ (centreRep ρ) 1 c) = 0 →
      CharacterDuality.resH1 X Dℂ ((res E).comp (φ : Hv →* Γ)).range (QuotientAddGroup.mk z) = 0 := by
    intro Hv _ _ _ φ hφ
    rw [map_cohomologyπ_eq_zero_iff] at hφ
    obtain ⟨b, hb⟩ := hφ
    rw [CharacterDuality.resH1_mk_eq_zero_iff]
    refine ⟨(asLin ρ b).toAddMonoidHom.comp e.toAddMonoidHom, ?_⟩
    rintro ⟨_, τ, rfl⟩ a
    have hb' : val (centreRep ρ) (inflateCocycle hρ he z) (φ τ) = (centreRep ρ).ρ (φ τ) b - b := by
      rw [hc]
      exact hb τ
    exact res_of_local φ hρ he z b τ hb' a
  rintro (v | w)
  · have hv := ((mem_absoluteSha _ _).1 hx').1 v
    rw [localCohomologyMap_eq_map] at hv
    exact key (decompositionHom (v.adicCompletion F) ((PlaceEmbeddings.standard F).finite v)) hv
  · have hw := ((mem_absoluteSha _ _).1 hx').2 w.1 w.2
    rw [localCohomologyMap_eq_map] at hw
    exact key (decompositionHom w.1.Completion ((PlaceEmbeddings.standard F).infinite w.1)) hw

/-- Inflation on classes trivial on every decomposition subgroup. -/
def kerOneHom (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) :
    CharacterDuality.sha X Dℂ (decomp E) →+ kerOne ρ hρ where
  toFun c := ⟨inflateH1 hρ he c.1, inflateH1_mem_kerOne hρ he c.1 c.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' c c' := Subtype.ext (map_add _ c.1 c'.1)

/-- The localization kernel of the dual torus is the group of classes of crossed
homomorphisms of `Gal(E/F)` trivial on every decomposition subgroup. -/
def kerOneEquiv (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (hE : (res (F := F) E).ker ≤ ρ.ker) :
    CharacterDuality.sha X Dℂ (decomp E) ≃+ kerOne ρ hρ :=
  AddEquiv.ofBijective (kerOneHom hρ he)
    ⟨fun c c' h => Subtype.ext (inflateH1_injective hρ he (congrArg Subtype.val h)),
      fun x => by
        obtain ⟨c, hc, hcx⟩ := exists_of_mem_kerOne hρ he hE x.1 x.2
        exact ⟨⟨c, hc⟩, Subtype.ext hcx⟩⟩

theorem kerOneEquiv_apply (hρ : IsOpen (ρ.ker : Set Γ))
    (he : ∀ σ x, e (X.ρ (res E σ) x) = ρ σ (e x)) (hE : (res (F := F) E).ker ≤ ρ.ker)
    (c : CharacterDuality.sha X Dℂ (decomp E)) :
    (kerOneEquiv hρ he hE c).1 = inflateH1 hρ he c.1 := rfl

end Comparison

end Langlands.Stabilization.Elliptic.KerOneFiniteLevel
