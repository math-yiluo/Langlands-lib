import Langlands.Stabilization.Elliptic.AdelicTorusLocalCompatibility
import Langlands.Endoscopy.LocalDuality.FixedDualPullbackContinuity
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Change of local coordinates in torus duality -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.LocalTorusComparison

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality
open GroupScheme.TorusPointsTensorGalois TwistedConjugacy StarActionFiniteStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Abstract

variable {A B C : Type} [CommGroup A] [CommGroup B] [CommGroup C]

/-- Change the domain of a character by an isomorphism. -/
def precomp (f : A ≃* B) : (B →* ℂˣ) ≃* (A →* ℂˣ) where
  toFun χ := χ.comp f.toMonoidHom
  invFun χ := χ.comp f.symm.toMonoidHom
  left_inv χ := MonoidHom.ext fun x => congrArg χ (f.apply_symm_apply x)
  right_inv χ := MonoidHom.ext fun x => congrArg χ (f.symm_apply_apply x)
  map_mul' _ _ := rfl

/-- Transposition of a perfect pairing of finite groups by evaluation. -/
def transpose [Finite A] (d : B ≃* (A →* ℂˣ)) : A ≃* (B →* ℂˣ) :=
  have : NeZero ((Monoid.exponent A : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  (CommGroup.monoidHomMonoidHomEquiv A ℂ).symm.trans (precomp d)

theorem transpose_apply [Finite A] (d : B ≃* (A →* ℂˣ)) (a : A) (b : B) :
    transpose d a b = d b a := rfl

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B]

private theorem leftInvH1 (e : A ≃* B)
    (h : ∀ (σ : Γ) (a : A), e (σ • a) = σ • e a)
    (k : ∀ (σ : Γ) (b : B), e.symm (σ • b) = σ • e.symm b)
    (x : StableOrbit.LocallyConstantH1 Γ A) :
    mapContinuousH1Hom e.symm.toMonoidHom k (mapContinuousH1Hom e.toMonoidHom h x) = x := by
  apply Subtype.ext
  obtain ⟨z, _, hz⟩ := x.property
  change mapH1 e.symm.toMonoidHom k (mapH1 e.toMonoidHom h x.val) = x.val
  rw [← hz]
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ => e.symm_apply_apply (z.val σ)))

/-- Transport a locally constant class along an equivariant isomorphism. -/
def changeH1 (e : A ≃* B) (h : ∀ (σ : Γ) (a : A), e (σ • a) = σ • e a) :
    StableOrbit.LocallyConstantH1 Γ A ≃* StableOrbit.LocallyConstantH1 Γ B :=
  let k : ∀ (σ : Γ) (b : B), e.symm (σ • b) = σ • e.symm b := fun σ b => by
    apply e.injective
    rw [h, e.apply_symm_apply, e.apply_symm_apply]
  { mapContinuousH1Hom e.toMonoidHom h with
    invFun := mapContinuousH1Hom e.symm.toMonoidHom k
    left_inv := leftInvH1 e h k
    right_inv := leftInvH1 e.symm k h }

end Abstract

section Chart

variable {Γ M N : Type} [Group Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}

private theorem pullback_inverse (D : ρ.Equiv τ) (κ : fixedDual ρ) :
    fixedDualPullback D.toIntertwiningMap (fixedDualPullback D.symm.toIntertwiningMap κ) = κ := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change κ.val (ofAdd (D.symm (D x.toAdd))) = κ.val (ofAdd x.toAdd)
  rw [D.symm_apply_apply]

/-- Push a fixed character forward along an equivariant lattice equivalence. -/
def pushFixed (D : ρ.Equiv τ) : fixedDual ρ ≃* fixedDual τ :=
  { fixedDualPullback D.symm.toIntertwiningMap with
    invFun := fixedDualPullback D.toIntertwiningMap
    left_inv := pullback_inverse D
    right_inv := pullback_inverse D.symm }

theorem pushFixed_apply (D : ρ.Equiv τ) (κ : fixedDual ρ) (ν : M) :
    (pushFixed D κ).val (ofAdd (D ν)) = κ.val (ofAdd ν) :=
  congrArg (fun ξ : fixedDual ρ => ξ.val (ofAdd ν)) ((pushFixed D).symm_apply_apply κ)

/-- The equivariant lattice comparison induces a comparison on connected components. -/
def pushComponents (D : ρ.Equiv τ) : Components ρ ≃* Components τ :=
  QuotientGroup.congr _ _ (pushFixed D) (by
    have he : Continuous (pushFixed D) := continuous_fixedDualPullback D.symm.toIntertwiningMap
    have hi : Continuous (pushFixed D).symm := continuous_fixedDualPullback D.toIntertwiningMap
    have hf := he.mapsTo_connectedComponent 1
    have hb := hi.mapsTo_connectedComponent 1
    rw [map_one] at hf hb
    apply le_antisymm
    · rintro _ ⟨κ, hκ, rfl⟩
      exact hf hκ
    · intro ξ hξ
      exact ⟨(pushFixed D).symm ξ, hb hξ, (pushFixed D).apply_symm_apply ξ⟩)

theorem pushComponents_apply (D : ρ.Equiv τ) (κ : fixedDual ρ) :
    pushComponents D (component ρ κ) = component τ (pushFixed D κ) := rfl

end Chart

section Field

variable (F : Type) [Field F] (L : Type) [Field L] [Algebra F L]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure L
local notation "Δ" => Gal(AlgebraicClosure L/L)
local notation "b" => algebraBaseMap F L
local notation "c" => algebraBaseMap F M
local notation "i" => algebraBaseMap L M
local notation "hc" => Lie.algebraBaseMap_tower (k := F) («K» := L) (L := M)

/-- The torus at the place is the base change to the local field. -/
abbrev atField := baseChanged F L T

theorem local_isTorus (hT : IsTorus T.toGrp) : IsTorus (atField F L T).toGrp :=
  hT.baseChange

/-- Identify the local coefficient groups by the pullback property. -/
def pointEquiv : LocalPoints F L T ≃* Lie.AffinePoints (atField F L T).toGrp M :=
  (Lie.affineBaseChangeEquiv F L T.toGrp M).symm

theorem pointEquiv_smul (σ : Δ) (a : LocalPoints F L T) :
    pointEquiv F L T (σ • a) = σ • pointEquiv F L T a := by
  apply (Lie.affineBaseChangeEquiv F L T.toGrp M).injective
  exact ((Lie.affineBaseChangeEquiv F L T.toGrp M).apply_symm_apply _).trans
    ((Lie.affineBaseChangeEquiv_naturality F L T.toGrp σ.toAlgHom (pointEquiv F L T a)).trans
      (congrArg (Lie.affineMap T.toGrp (σ.toAlgHom.restrictScalars F))
        ((Lie.affineBaseChangeEquiv F L T.toGrp M).apply_symm_apply a))).symm

/-- The comparison on classes uses the same local Galois group. -/
def classEquiv : LocalTorusH1 F L T ≃* TorusH1 L M (atField F L T) :=
  changeH1 (pointEquiv F L T) (pointEquiv_smul F L T)

variable {T} {U : CommGroupScheme (Spec (CommRingCat.of F))}

theorem pointEquiv_map (f : T ⟶ U) (a : LocalPoints F L T) :
    pointEquiv F L U (localPointMap F L f a) = affinePointsTarget (atField F L T).toGrp
      (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map f)) (CommAlgCat.of L M)
        (pointEquiv F L T a) := by
  apply (Lie.affineBaseChangeEquiv F L U.toGrp M).injective
  exact ((Lie.affineBaseChangeEquiv F L U.toGrp M).apply_symm_apply _).trans
    ((Lie.affineBaseChangeEquiv_target F L (CommGroupScheme.groupHom f) (pointEquiv F L T a)).trans
      (congrArg (localPointMap F L f)
        ((Lie.affineBaseChangeEquiv F L T.toGrp M).apply_symm_apply a))).symm

theorem classEquiv_map (f : T ⟶ U)
    (z : Cocycle Δ (LocalPoints F L T)) (hz : IsLocallyConstant z.val)
    (z' : Cocycle Δ (LocalPoints F L U)) (hz' : IsLocallyConstant z'.val)
    (he : ∀ σ, z'.val σ = localPointMap F L f (z.val σ)) :
    classEquiv F L U (lcClass z' hz') = torusH1Map L M ((CommGroupScheme.baseChange b).map f)
      (classEquiv F L T (lcClass z hz)) := by
  apply Subtype.ext
  exact congrArg (Quotient.mk _) (Subtype.ext (funext fun σ =>
    (congrArg (pointEquiv F L U) (he σ)).trans (pointEquiv_map F L f (z.val σ))))

variable (T)

theorem split_closure {k : Type} [Field k] [CharZero k]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (hS : IsTorus S.toGrp) :
    IsSplitTorus (baseChanged k (AlgebraicClosure k) S).toGrp := by
  obtain ⟨E, _, _, _, _, hs⟩ := torusFiniteGaloisSplitting k S.toGrp hS
  let j : E →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let : Algebra E (AlgebraicClosure k) := j.toRingHom.toAlgebra
  let : IsScalarTower k E (AlgebraicClosure k) := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  exact hs.baseChange_fieldTower k E (AlgebraicClosure k) S.toGrp

variable [NumberField F] (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

/-- Extend the geometric lattice via `j` and identify direct and iterated base changes. -/
def chart (hT : IsTorus T.toGrp) :
    Representation.Equiv ((geometricAction F T).comp (decompositionMonoidHom L j))
      (torusAction L M (atField F L T)) := by
  letI : Algebra K M := j.toRingHom.toAlgebra
  letI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have hs := split_closure T hT
  let e := AddEquiv.ofBijective (cocharacterLattice.towerExtension F K M T)
    (cocharacterLattice.towerExtension_bijective F K M T hs)
  let d := cocharacterLattice.congr (towerIsoOf b i T c hc)
  refine Representation.Equiv.mk (e.trans d).toIntLinearEquiv (fun σ => LinearMap.ext fun ν => ?_)
  have hs' := hs.baseChange_fieldTower F K M T.toGrp
  exact (congrArg d (cocharacterLattice.towerExtension_galois F K M T hs
    (decompositionMonoidHom L j σ) (σ.restrictScalars F)
    (fun x => (decompositionMonoidHom_apply j σ x).symm) ν)).trans
      (cocharacterLattice.galoisRepresentation_scalarExtension F L M T hs' σ (e ν))

variable {T}

omit [NumberField F] in
private theorem tower_map {E P : Type} [Field E] [Field P] [Algebra F E] [Algebra F P]
    [Algebra E P] [IsScalarTower F E P] (f : T ⟶ U) (x : cocharacterLattice (baseChanged F E T)) :
    cocharacterLattice.towerExtension F E P U (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F E)).map f) =
      cocharacterLattice.towerExtension F E P T x ≫ (CommGroupScheme.baseChange (algebraBaseMap F P)).map f := by
  simp only [cocharacterLattice.towerExtension, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    cocharacterLattice.baseChange_comp, cocharacterLattice.congr_apply, Iso.symm_hom, Category.assoc]
  have h := towerIsoOf_hom_naturality (algebraBaseMap F E) (algebraBaseMap E P) U
    (algebraBaseMap F P) Lie.algebraBaseMap_tower f
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv] at h
  rw [← h]

theorem chart_map (f : T ⟶ U) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (x : cocharacterLattice (baseChanged F K T)) :
    chart F L U j hU (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f) =
      chart F L T j hT x ≫ (CommGroupScheme.baseChange i).map ((CommGroupScheme.baseChange b).map f) := by
  let : Algebra K M := j.toRingHom.toAlgebra
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  change cocharacterLattice.congr (towerIsoOf b i U c hc)
    (cocharacterLattice.towerExtension F K M U (x ≫ _)) =
    cocharacterLattice.congr (towerIsoOf b i T c hc)
    (cocharacterLattice.towerExtension F K M T x) ≫ _
  rw [tower_map, cocharacterLattice.congr_apply, cocharacterLattice.congr_apply,
    Category.assoc, towerIsoOf_hom_naturality, Category.assoc]

theorem pushFixed_pullback (f : T ⟶ U) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (κT : fixedDual ((geometricAction F T).comp (decompositionMonoidHom L j)))
    (κU : fixedDual ((geometricAction F U).comp (decompositionMonoidHom L j)))
    (he : ∀ x, κT.val (ofAdd x) = κU.val (ofAdd
      (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f))) :
    IsDualPullback L M ((CommGroupScheme.baseChange b).map f)
      (pushFixed (chart F L T j hT) κT) (pushFixed (chart F L U j hU) κU) := by
  intro y
  obtain ⟨x, rfl⟩ := (chart F L T j hT).surjective y
  exact (pushFixed_apply (chart F L T j hT) κT x).trans ((he x).trans
    ((pushFixed_apply (chart F L U j hU) κU
      (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map f)).symm.trans
        (congrArg (fun a => (pushFixed (chart F L U j hU) κU).val (ofAdd a))
          (chart_map F L j f hT hU x))))

/-- The intrinsic local pairing in the coordinates of a torus over the number field. -/
def transport (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (e : TorusH1 L M (atField F L T) ≃* (Components (torusAction L M (atField F L T)) →* ℂˣ)) :
    LocalTorusH1 F L T ≃* (LocalComponents F T (decompositionMonoidHom L j) →* ℂˣ) :=
  ((classEquiv F L T).trans e).trans (precomp (pushComponents (chart F L T j hT)))

theorem transport_apply (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (e : TorusH1 L M (atField F L T) ≃* (Components (torusAction L M (atField F L T)) →* ℂˣ))
    (y : LocalTorusH1 F L T) (κ : fixedDual ((geometricAction F T).comp (decompositionMonoidHom L j))) :
    transport F L j T hT e y (component _ κ) =
      e (classEquiv F L T y) (component _ (pushFixed (chart F L T j hT) κ)) := rfl

/-- Transport a natural family, extending it by the trivial map off the tori. -/
theorem transport_family
    (d : ∀ (S : CommGroupScheme (Spec (CommRingCat.of L))), IsTorus S.toGrp →
      TorusH1 L M S ≃* (Components (torusAction L M S) →* ℂˣ))
    (hd : ∀ (S R : CommGroupScheme (Spec (CommRingCat.of L))) (f : S ⟶ R)
      (hS : IsTorus S.toGrp) (hR : IsTorus R.toGrp)
      (κ : fixedDual (torusAction L M S)) (ξ : fixedDual (torusAction L M R)),
      IsDualPullback L M f κ ξ → ∀ y,
        d R hR (torusH1Map L M f y) (component _ ξ) = d S hS y (component _ κ)) :
    ∃ e : ∀ T : CommGroupScheme (Spec (CommRingCat.of F)),
        LocalTorusH1 F L T →* (LocalComponents F T (decompositionMonoidHom L j) →* ℂˣ),
      IsNaturalLocalPairing F L j e ∧ ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp),
        e T = (transport F L j T hT (d _ (local_isTorus F L T hT))).toMonoidHom := by
  classical
  let e : ∀ T : CommGroupScheme (Spec (CommRingCat.of F)),
      LocalTorusH1 F L T →* (LocalComponents F T (decompositionMonoidHom L j) →* ℂˣ) := fun T =>
    if hT : IsTorus T.toGrp then (transport F L j T hT (d _ (local_isTorus F L T hT))).toMonoidHom else 1
  have he (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
      e T = (transport F L j T hT (d _ (local_isTorus F L T hT))).toMonoidHom := dite_eq_left hT
  refine ⟨e, ?_, he⟩
  intro T U f hT hU κ ξ hκξ z hz z' hz' hzz
  rw [he U hU, he T hT]
  have hn := hd _ _ _ (local_isTorus F L T hT) (local_isTorus F L U hU) _ _
    (pushFixed_pullback F L j f hT hU κ ξ hκξ) (classEquiv F L T (lcClass z hz))
  rw [← classEquiv_map F L f z hz z' hz' hzz] at hn
  exact hn

end Field

end Langlands.Stabilization.Elliptic.LocalTorusComparison
