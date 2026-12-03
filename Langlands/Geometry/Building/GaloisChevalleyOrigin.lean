import Langlands.Geometry.Building.PinnedChevalleyApartment
import Langlands.Geometry.Building.SplitApartmentGaloisFixedPoint
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # The split Chevalley origin of a Galois-compatible pinning is Galois fixed -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Geometry.Building Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open Langlands.GroupScheme.RealTorusSpace

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.GroupScheme

variable {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom H.X.hom]

local instance instClosedInclusion (p : SplitPinning H) : IsClosedImmersion p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1

local instance instMonoInclusion (p : SplitPinning H) : Mono p.inclusion.hom.hom.left := by
  infer_instance

local instance instFinite (p : SplitPinning H) : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
local instance instFree (p : SplitPinning H) : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
local instance instReduced (p : SplitPinning H) : p.rootDatum.IsReduced := p.isReduced

local instance instAffineHom {p : SplitPinning H} {C : ChevalleyData p.rootDatum p.base}
    (M : C.ChevGroup F) : IsAffineHom M.H.X.hom := M.affine
local instance instAffine {p : SplitPinning H} {C : ChevalleyData p.rootDatum p.base}
    (M : C.ChevGroup F) : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance instSmooth {p : SplitPinning H} {C : ChevalleyData p.rootDatum p.base}
    (M : C.ChevGroup F) : Smooth M.H.X.hom := M.smooth
local instance instMonoTorus {p : SplitPinning H} {C : ChevalleyData p.rootDatum p.base}
    (M : C.ChevGroup F) : Mono M.t.hom.hom.left := by
  let : IsClosedImmersion M.t.hom.hom.left := M.isMaximalTorus.2.1
  infer_instance

namespace SplitPinning

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  {C : ChevalleyData p.rootDatum p.base} (M : C.ChevGroup k)
  (ω : AddValuation k (WithTop ℝ)) (order : kˣ → ℝ)
  (horder : ∀ x : kˣ, ω (x : k) = ((order x : ℝ) : WithTop ℝ))
  (hvalues : 3 ≤ (Set.range ω).encard)

/-- A vector of `V(T)` killed by every simple root of the pinning is killed by every
root, so it lies in the common root kernel. -/
theorem mem_rootAnnihilator_of_simple {w : V p.torus}
    (hw : ∀ a : p.base.support, eval p.torus (p.rootDatum.root a) w = 0) :
    w ∈ rootAnnihilator p.inclusion := by
  rw [Langlands.Geometry.Building.mem_rootAnnihilator]
  intro χ hχ
  have hχ' : χ ∈ Set.range p.rootDatum.root := by
    rw [p.isRootDatum.2.1]
    exact hχ
  obtain ⟨j, rfl⟩ := hχ'
  let L : characterLattice p.torus →+ ℝ :=
    AddMonoidHom.mk' (fun χ => eval p.torus χ w) (by
      intro χ ψ
      simp only [eval_eq_pair, TensorProduct.tmul_add, map_add, LinearMap.add_apply])
  have hle : Submodule.span ℤ (p.rootDatum.root '' (p.base.support : Set p.rootIndex)) ≤
      LinearMap.ker L.toIntLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    exact hw ⟨a, ha⟩
  exact hle (p.base.root_mem_span_int j)

/-- **Simple-root characterization of the origin.** A point of the pinned apartment whose
value at the unit point of a normalized map of every simple root is `0` is the unadjusted
origin of the pinning. -/
theorem eq_chevalleyApartmentOrigin_of_unitPoint (f : p.NormalizedSimpleRootParametrizations)
    (x : (p.chevalleyApartment M ω order horder hvalues).Apartment)
    (hx : ∀ a : p.base.support, x.val (p.rootDatum.root a) (f a).unitPoint = 0) :
    x = p.chevalleyApartmentOrigin M ω order horder hvalues := by
  set o := p.chevalleyApartmentOrigin M ω order horder hvalues
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (x -ᵥ o)
  have hxw : x = (Submodule.Quotient.mk w : TranslationSpace p.inclusion) +ᵥ o := by
    rw [hw, vsub_vadd]
  have hsimple : ∀ a : p.base.support, eval p.torus (p.rootDatum.root a) w = 0 := by
    intro a
    have h1 := hx a
    have h0 : o.val (p.rootDatum.root a) (f a).unitPoint = 0 := by
      rw [NormalizedRootParametrization.unitPoint,
        p.chevalleyApartmentOrigin_normalizedRootValue M ω order horder hvalues a (f a) 1,
        AddValuation.map_one]
    rw [hxw, KPApartmentData.val_mk_vadd, RootFunctionFamily.vadd_apply, h0, zero_add] at h1
    exact_mod_cast h1
  rw [hxw, (Submodule.Quotient.mk_eq_zero _).2 (p.mem_rootAnnihilator_of_simple hsimple),
    zero_vadd]

end SplitPinning

namespace GaloisCompatiblePinningData

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "G_K" => baseChanged k K G

local instance instAffineHomBaseChange : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

variable (D : GaloisCompatiblePinningData k K G)

local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) D.torus
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange b) D.inclusion

/-- The pinning torus isomorphism as an isomorphism of underlying group schemes. -/
def torusGrpIso : D.pinning.torus.toGrp ≅ (T_K).toGrp where
  hom := CommGroupScheme.groupHom D.torusIso.hom
  inv := CommGroupScheme.groupHom D.torusIso.inv
  hom_inv_id := congrArg Additive.toMul D.torusIso.hom_inv_id
  inv_hom_id := congrArg Additive.toMul D.torusIso.inv_hom_id

/-- The base change of the descended torus is a split torus. -/
theorem isSplitTorus_baseChange : IsSplitTorus (T_K).toGrp :=
  IsSplitTorus.of_iso D.torusGrpIso.symm D.pinning.isSplitTorus

/-- The base change of the descended torus inclusion is a maximal torus. -/
theorem isMaximalTorus_baseChange : IsMaximalTorus (T := T_K) i_K := by
  have h := D.pinning.isMaximalTorus
  rw [D.inclusion_eq] at h
  exact (IsMaximalTorus.iso_comp_iff D.torusGrpIso i_K).1 h

local instance instMonoBaseChange : Mono (i_K).hom.hom.left := by
  let : IsClosedImmersion (i_K).hom.hom.left := D.isMaximalTorus_baseChange.2.1
  infer_instance

variable {C : ChevalleyData D.pinning.rootDatum D.pinning.base} (M : C.ChevGroup K)
  (ω : AddValuation K (WithTop ℝ)) (order : Kˣ → ℝ)
  (horder : ∀ x : Kˣ, ω (x : K) = ((order x : ℝ) : WithTop ℝ))
  (hvalues : 3 ≤ (Set.range ω).encard)

private theorem square :
    D.pinning.inclusion ≫ (Iso.refl G_K).hom = CommGroupScheme.groupHom D.torusIso.hom ≫ i_K := by
  rw [Iso.refl_hom, Category.comp_id, D.inclusion_eq]

/-- The split apartment of the base-changed torus `T_K`, transported from the pinned
Chevalley model of the given pinning. -/
def chevalleyApartment : KPApartmentData (S := T_K) i_K order :=
  (D.pinning.chevalleyApartment M ω order horder hvalues).transport D.torusIso (Iso.refl G_K)
    (square D)

/-- The unadjusted point of the pinning over `K`, as a point of the apartment of `T_K`. -/
def chevalleyOrigin : (D.chevalleyApartment M ω order horder hvalues).Apartment :=
  (D.pinning.chevalleyApartment M ω order horder hvalues).apartmentTransportEquiv D.torusIso
    (Iso.refl G_K) (square D) (D.pinning.chevalleyApartmentOrigin M ω order horder hvalues)

/-- Values of the transported origin are those of the pinned origin on the corresponding
characters of `T_K`. -/
theorem chevalleyOrigin_value (a : characterLattice D.pinning.torus) (g : rationalPoints G_K) :
    (D.chevalleyOrigin M ω order horder hvalues).val (characterLattice.congr D.torusIso a) g =
      (D.pinning.chevalleyApartmentOrigin M ω order horder hvalues).val a g := by
  have h := (D.pinning.chevalleyApartment M ω order horder hvalues).apartmentTransportEquiv_value
    D.torusIso (Iso.refl G_K) (square D)
    (D.pinning.chevalleyApartmentOrigin M ω order horder hvalues) a g
  have hg : rationalPoints.map (Iso.refl G_K).hom g = g := by
    rw [rationalPoints.map_apply, Iso.refl_hom]
    exact Category.comp_id g
  rw [hg] at h
  exact h

/-- **Galois invariance of the split Chevalley origin.** For a Galois-compatible pinning
and a valuation of `K` invariant under `Aut_k(K)`, the unadjusted point of the pinning
in the apartment of `T_K` is fixed by every coefficient automorphism. -/
theorem galoisAction_chevalleyOrigin (hω : ∀ (σ : K ≃ₐ[k] K) (x : K), ω (σ x) = ω x)
    (σ : K ≃ₐ[k] K) :
    RootFunctionFamily.galoisAction k K D.torus G σ
        (D.chevalleyOrigin M ω order horder hvalues).val =
      (D.chevalleyOrigin M ω order horder hvalues).val := by
  set E := D.chevalleyApartment M ω order horder hvalues
  set o := D.chevalleyOrigin M ω order horder hvalues
  have hadd : ∀ x y : Kˣ, order (x * y) = order x + order y := by
    intro x y
    have h := horder (x * y)
    rw [Units.val_mul, AddValuation.map_mul, horder x, horder y, ← WithTop.coe_add] at h
    exact (WithTop.coe_inj.1 h).symm
  have hωo : ∀ (τ : K ≃ₐ[k] K) (t : Kˣ), order (Units.map τ.toMonoidHom t) = order t := by
    intro τ t
    have h := horder (Units.map τ.toMonoidHom t)
    rw [Units.coe_map] at h
    change ω (τ (t : K)) = _ at h
    rw [hω, horder t] at h
    exact (WithTop.coe_inj.1 h).symm
  have hstable := KPApartmentData.galoisStable_of_isSplitTorus k K D.inclusion
    D.pinning.isConnectedReductive D.isSplitTorus_baseChange D.isMaximalTorus_baseChange
    hadd hωo E
  let y : E.Apartment := ⟨_, hstable σ o.val o.mem⟩
  let e := (D.pinning.chevalleyApartment M ω order horder hvalues).apartmentTransportEquiv
    D.torusIso (Iso.refl G_K) (square D)
  have hy : e.symm y = D.pinning.chevalleyApartmentOrigin M ω order horder hvalues := by
    apply D.pinning.eq_chevalleyApartmentOrigin_of_unitPoint M ω order horder hvalues D.rootMaps
    intro a
    have hu := SplitPinning.RootMapsGaloisCompatible.unitPoints k K D.pinning D.rootMaps D.action
      D.rootMaps_compatible σ⁻¹ a
    have hr := D.action_root σ⁻¹ a
    have hval : (e.symm y).val (D.pinning.rootDatum.root a) (D.rootMaps a).unitPoint =
        y.val (characterLattice.congr D.torusIso (D.pinning.rootDatum.root a))
          (D.rootMaps a).unitPoint := by
      have h := (D.pinning.chevalleyApartment M ω order horder hvalues).apartmentTransportEquiv_value
        D.torusIso (Iso.refl G_K) (square D) (e.symm y) (D.pinning.rootDatum.root a)
        (D.rootMaps a).unitPoint
      have hg : rationalPoints.map (Iso.refl G_K).hom (D.rootMaps a).unitPoint =
          (D.rootMaps a).unitPoint := by
        rw [rationalPoints.map_apply, Iso.refl_hom]
        exact Category.comp_id _
      rw [hg, Equiv.apply_symm_apply] at h
      exact h.symm
    rw [hval]
    change RootFunctionFamily.galoisAction k K D.torus G σ o.val _ _ = 0
    rw [RootFunctionFamily.galoisAction_apply, ← hr, hu, D.chevalleyOrigin_value,
      SplitPinning.NormalizedRootParametrization.unitPoint,
      D.pinning.chevalleyApartmentOrigin_normalizedRootValue M ω order horder hvalues _ _ 1,
      AddValuation.map_one]
  have hy' : y = o := by
    rw [← Equiv.apply_symm_apply e y, hy]
    rfl
  exact congrArg (fun z : E.Apartment => z.val) hy'

end GaloisCompatiblePinningData

end Langlands.GroupScheme
