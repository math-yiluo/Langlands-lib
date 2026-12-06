import Langlands.Geometry.Building.Kottwitz.TorusGaloisDescent
import Langlands.Geometry.Building.TorusRelativeRestrictionGalois
import Langlands.Geometry.Building.TowerGaloisTransport
import Langlands.Geometry.Building.UnramifiedApartmentDescentTorsor

/-! # Galois fixedness from an intermediate relative apartment -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

variable {k K E : Type u} [Field k] [Field K] [Field E]
  [Algebra k K] [Algebra k E] [Algebra K E] [IsScalarTower k K E]
  [Normal k K] [IsGalois K E] [FiniteDimensional K E]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of K))}
  {j : T.toGrp ⟶ G}

local notation "b" => algebraBaseMap k K
local notation "c" => algebraBaseMap K E
local notation "d" => algebraBaseMap k E
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "T_E" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange d) T
local notation "T_KE" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange c) T_K
local notation "G_K" => baseChanged k K G
local notation "G_E" => baseChanged k E G
local notation "G_KE" => baseChanged K E G_K
local notation "j_K" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) j :
  CommGroupScheme.toGrp T_K ⟶ G_K)
local notation "j_E" => (CategoryTheory.Functor.map (GroupScheme.baseChange d) j :
  CommGroupScheme.toGrp T_E ⟶ G_E)
local notation "j_KE" => (CategoryTheory.Functor.map (GroupScheme.baseChange c) j_K :
  CommGroupScheme.toGrp T_KE ⟶ G_KE)
local notation "e" => torusTowerIso k K E T
local notation "p" => Iso.symm (towerBaseChangeIso k K E G)
local notation "hsq" => towerBaseChangeIso_square k K E j

private instance affineIntermediate : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance affineDirect : IsAffineHom (G_E).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom d)
  infer_instance

private instance affineIterated : IsAffineHom (G_KE).X.hom := by
  change IsAffineHom (Limits.pullback.snd (G_K).X.hom c)
  infer_instance

private instance smoothIntermediate : Smooth (G_K).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom b)
  infer_instance

private instance smoothDirect : Smooth (G_E).X.hom := by
  change Smooth (Limits.pullback.snd G.X.hom d)
  infer_instance

private instance smoothIterated : Smooth (G_KE).X.hom := by
  change Smooth (Limits.pullback.snd (G_K).X.hom c)
  infer_instance

private instance affineIntermediateTorus : IsAffineHom (T_K).toGrp.X.hom := by
  change IsAffineHom (Limits.pullback.snd T.toGrp.X.hom b)
  infer_instance

private instance finiteTypeIntermediateTorus : LocallyOfFiniteType (T_K).toGrp.X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd T.toGrp.X.hom b)
  infer_instance

local notation "DirectApartment[" ω ", " hm "]" => @KPApartmentData E _ T_E G_E j_E hm
  (affineDirect (G := G) (E := E)) ω

private theorem rationalPoints_map_inverse_of_eq {F : Type u} [Field F]
    {H H' : GroupScheme (Spec (CommRingCat.of F))} (q : H ≅ H')
    (x : rationalPoints H) (y : rationalPoints H')
    (h : rationalPoints.map q.hom x = y) : rationalPoints.map q.symm.hom y = x := by
  let r := rationalPoints.mapEquiv q
  show r.symm y = x
  exact (congrArg r.symm h).symm.trans (r.symm_apply_apply x)

set_option maxHeartbeats 400000 in
omit [Normal k K] [IsGalois K E] [FiniteDimensional K E] [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom] in
private theorem tower_rationalExtend_inverse (g : rationalPoints G_K) :
    rationalPoints.map (p).hom (relativeRationalExtend k K E G g) = rationalExtend K E G_K g := by
  exact rationalPoints_map_inverse_of_eq (F := E) (H := G_KE) (H' := G_E)
    (towerBaseChangeIso k K E G) (rationalExtend K E G_K g) (relativeRationalExtend k K E G g)
    (towerBaseChangeIso_map_rationalExtend k K E G g)

omit [Normal k K] [IsGalois K E] [FiniteDimensional K E]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom T.toGrp.X.hom]
  [LocallyOfFiniteType T.toGrp.X.hom] in
private theorem torusTowerMap_comp_hom (s : S ⟶ T_K) :
    torusTowerMap (E := E) s ≫ (e).hom = (CommGroupScheme.baseChange c).map s := by
  rw [torusTowerMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option maxHeartbeats 1000000 in
omit [Normal k K] [IsGalois K E] [FiniteDimensional K E] [IsAffineHom T.toGrp.X.hom]
  [LocallyOfFiniteType T.toGrp.X.hom] in
/-- Torus restriction of a root function followed by restriction of its argument
from the intermediate field agrees under the tower base-change isomorphisms. -/
theorem towerRestriction_eval
    [hm : Mono (j_E).hom.hom.left] [hm' : Mono (j_KE).hom.hom.left]
    {s : S ⟶ T_K} (hS : IsSplitTorus S.toGrp)
    (hTE : IsSplitTorus (T_E).toGrp) (hTKE : IsSplitTorus (T_KE).toGrp)
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_E) j_E)
    (hOppTower : RelativeRoot.HasOppositeFactorPairs (T := T_KE) j_KE)
    {φ : RootFunctionFamily T_E G_E}
    (hφ : IsRootDatumValuation j_E φ)
    {ψ : RootFunctionFamily T_KE G_KE} (hval : RootFunctionFamily.transportEquiv e p φ = ψ)
    (hψ : IsRootDatumValuation j_KE ψ)
    (a : characterLattice S) (g : rationalPoints G_K) :
    @torusRestrictedRootFunctionFamily E _ ((CommGroupScheme.baseChange c).obj S)
      T_E G_E j_E affineDirect hm φ smoothDirect (hS.baseChange c) hTE hOpp hφ
      (torusTowerMap (E := E) s) (characterLattice.baseChange c S a)
      (relativeRationalExtend k K E G g) =
    @torusRestrictedRootFunctionFamily E _ ((CommGroupScheme.baseChange c).obj S)
      T_KE G_KE j_KE affineIterated hm' ψ smoothIterated
      (hS.baseChange c) hTKE hOppTower hψ ((CommGroupScheme.baseChange c).map s)
      (characterLattice.baseChange c S a) (rationalExtend K E G_K g) := by
  exact @torusRestrictedRootFunctionFamily_transport_of_eq E _
    ((CommGroupScheme.baseChange c).obj S) T_E T_KE G_E G_KE j_E j_KE
    affineDirect affineIterated hm hm' smoothDirect smoothIterated φ
    (hS.baseChange c) hTE hTKE hOpp hOppTower hφ e p hsq ψ hval hψ (torusTowerMap (E := E) s)
    ((CommGroupScheme.baseChange c).map s) (characterLattice.baseChange c S a)
    (relativeRationalExtend k K E G g) (rationalExtend K E G_K g)
    (torusTowerMap_comp_hom s) (tower_rationalExtend_inverse (E := E) g)

set_option maxHeartbeats 1000000 in
omit [Normal k K] [FiniteDimensional K E] in
private theorem eq_of_intermediate_restricted_eval
    [hm : Mono (j_E).hom.hom.left] [Mono (j_KE).hom.hom.left]
    [Finite (relativeRoots (T := T_KE) j_KE)]
    {i : S.toGrp ⟶ G_K} {s : S ⟶ T_K}
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hfactor : CommGroupScheme.groupHom s ≫ j_K = i)
    (hT : IsTorus (T_K).toGrp)
    (hTE : IsSplitTorus (T_E).toGrp) (hTKE : IsSplitTorus (T_KE).toGrp)
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_E) j_E)
    (hOppTower : RelativeRoot.HasOppositeFactorPairs (T := T_KE) j_KE)
    (ω : Eˣ →* Multiplicative ℝ)
    (hω : ∃ t : Kˣ, (ω (Units.map (algebraMap K E).toMonoidHom t)).toAdd ≠ 0)
    (D : DirectApartment[fun t => (ω t).toAdd, hm])
    (x y : D.Apartment)
    (hx : ∀ τ : E ≃ₐ[K] E,
      RootFunctionFamily.galoisAction k E T G (τ.restrictScalars k) x.val = x.val)
    (hy : ∀ τ : E ≃ₐ[K] E,
      RootFunctionFamily.galoisAction k E T G (τ.restrictScalars k) y.val = y.val)
    (hxy : ∀ (a : characterLattice S) (g : rationalPoints G_K),
      torusRestrictedRootFunctionFamily (S := (CommGroupScheme.baseChange c).obj S)
        (T := T_E) (G := G_E) (i := j_E) (hs.1.1.baseChange c) hTE hOpp
        x.isValuation (torusTowerMap (E := E) s) (characterLattice.baseChange c S a)
        (relativeRationalExtend k K E G g) =
      torusRestrictedRootFunctionFamily (S := (CommGroupScheme.baseChange c).obj S)
        (T := T_E) (G := G_E) (i := j_E) (hs.1.1.baseChange c) hTE hOpp
        y.isValuation (torusTowerMap (E := E) s) (characterLattice.baseChange c S a)
        (relativeRationalExtend k K E G g)) : x = y := by
  let D' := D.transport e p hsq
  let f := D.apartmentTransportEquiv e p hsq
  let x' := f x
  let y' := f y
  have hx' (τ : E ≃ₐ[K] E) :
      RootFunctionFamily.galoisAction K E T_K G_K τ x'.val = x'.val :=
    (RootFunctionFamily.galoisAction_tower_fixed_iff k K E T G τ x.val).mpr (hx τ)
  have hy' (τ : E ≃ₐ[K] E) :
      RootFunctionFamily.galoisAction K E T_K G_K τ y'.val = y'.val :=
    (RootFunctionFamily.galoisAction_tower_fixed_iff k K E T G τ y.val).mpr (hy τ)
  have hfactor' : CommGroupScheme.groupHom ((CommGroupScheme.baseChange c).map s) ≫ j_KE =
      (GroupScheme.baseChange c).map i := by
    rw [← hfactor, CategoryTheory.Functor.map_comp]
    rfl
  apply f.injective
  refine D'.eq_of_torusFieldRestricted_eq i hs.1.1 hs hT hTKE hOppTower hfactor' ω
    (fun _ => rfl) hω x' y' hx' hy' (RootFunctionFamily.ext ?_)
  intro a g
  exact (towerRestriction_eval hs.1.1 hTE hTKE hOpp hOppTower x.isValuation rfl
    x'.isValuation a g).symm.trans
    ((hxy a g).trans (towerRestriction_eval hs.1.1 hTE hTKE hOpp hOppTower y.isValuation rfl
      y'.isValuation a g))

set_option maxHeartbeats 1000000 in
/-- A split apartment point fixed over a normal intermediate field is fixed
over the ground field if its relative restriction is invariant on the
characters detected by the containing torus. -/
theorem KPApartmentData.galoisFixed_of_intermediate_restriction
    [hm : Mono (j_E).hom.hom.left] [Mono (j_KE).hom.hom.left]
    [Finite (relativeRoots (T := T_KE) j_KE)]
    {i : S.toGrp ⟶ G_K} {s : S ⟶ T_K}
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hfactor : CommGroupScheme.groupHom s ≫ j_K = i)
    (hT : IsTorus (T_K).toGrp)
    (hTE : IsSplitTorus (T_E).toGrp) (hTKE : IsSplitTorus (T_KE).toGrp)
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_E) j_E)
    (hOppTower : RelativeRoot.HasOppositeFactorPairs (T := T_KE) j_KE)
    (ω : Eˣ →* Multiplicative ℝ)
    (hω : ∃ t : Kˣ, (ω (Units.map (algebraMap K E).toMonoidHom t)).toAdd ≠ 0)
    (D : DirectApartment[fun t => (ω t).toAdd, hm])
    (hD : KPApartmentData.GaloisStable k E j D)
    (x : D.Apartment)
    (hx : ∀ τ : E ≃ₐ[K] E,
      RootFunctionFamily.galoisAction k E T G (τ.restrictScalars k) x.val = x.val)
    {φ : RootFunctionFamily S G_K} (hφ : φ.IsFixedOnRestrictedCharacters (T := T) s)
    (hmatch : ∀ (a : characterLattice S) (g : rationalPoints G_K),
      torusRestrictedRootFunctionFamily (S := (CommGroupScheme.baseChange c).obj S)
        (T := T_E) (G := G_E) (i := j_E) (hs.1.1.baseChange c) hTE hOpp
        x.isValuation (torusTowerMap (E := E) s) (characterLattice.baseChange c S a)
        (relativeRationalExtend k K E G g) = φ a g)
    (σ : E ≃ₐ[k] E) :
    RootFunctionFamily.galoisAction k E T G σ x.val = x.val := by
  let y := D.galoisAction k E j hD σ x
  have hy (τ : E ≃ₐ[K] E) :
      RootFunctionFamily.galoisAction k E T G (τ.restrictScalars k) y.val = y.val := by
    let act := RootFunctionFamily.galoisAction k E T G
    let τ' := Kottwitz.conjugateRelativeAut k K E σ.symm τ
    have hτ : τ.restrictScalars k * σ = σ * τ'.restrictScalars k := by
      ext z
      change τ (σ z) = σ (σ.symm (τ (σ.symm.symm z)))
      rw [AlgEquiv.symm_symm, σ.apply_symm_apply]
    change (act (τ.restrictScalars k) * act σ) x.val = act σ x.val
    rw [← map_mul, hτ, map_mul]
    exact congrArg (act σ) (hx τ')
  have hval : y = x :=
    eq_of_intermediate_restricted_eval hs hfactor hT hTE hTKE hOpp hOppTower ω hω D y x hy hx
      (torusRelativeRestrictedRootFunctionFamily_galois_eq
        hs hTE hOpp x.isValuation σ y.isValuation hφ hmatch)
  exact congrArg KPApartmentData.Apartment.val hval

local notation "hrev" => torusTransport_inverse_square (e) (p) (hsq)

private theorem transportEquiv_inverse_cancel {F : Type u} [Field F]
    {A B : CommGroupScheme (Spec (CommRingCat.of F))}
    {H J : GroupScheme (Spec (CommRingCat.of F))}
    (t : A ≅ B) (q : H ≅ J) (ψ : RootFunctionFamily B J) :
    RootFunctionFamily.transportEquiv t q (RootFunctionFamily.transportEquiv t.symm q.symm ψ) = ψ :=
  (RootFunctionFamily.transportEquiv t q).apply_symm_apply ψ

set_option maxHeartbeats 650000 in
/-- Transport a point from the iterated base change to the direct base change.
Fixedness over the intermediate field and invariance of the restricted values
imply fixedness over the ground field. -/
theorem KPApartmentData.galoisFixed_transport_of_intermediate_restriction
    [hm : Mono (j_E).hom.hom.left] [hm' : Mono (j_KE).hom.hom.left]
    [Finite (relativeRoots (T := T_KE) j_KE)]
    {i : S.toGrp ⟶ G_K} {s : S ⟶ T_K}
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s))
    (hfactor : CommGroupScheme.groupHom s ≫ j_K = i)
    (hT : IsTorus (T_K).toGrp)
    (hTE : IsSplitTorus (T_E).toGrp) (hTKE : IsSplitTorus (T_KE).toGrp)
    (hOpp : RelativeRoot.HasOppositeFactorPairs (T := T_E) j_E)
    (hOppTower : RelativeRoot.HasOppositeFactorPairs (T := T_KE) j_KE)
    (ω : Eˣ →* Multiplicative ℝ)
    (hω : ∃ t : Kˣ, (ω (Units.map (algebraMap K E).toMonoidHom t)).toAdd ≠ 0)
    (D' : @KPApartmentData E _ T_KE G_KE j_KE hm' affineIterated (fun t => (ω t).toAdd))
    (hstable : ∀ D : DirectApartment[fun t => (ω t).toAdd, hm],
      @KPApartmentData.GaloisStable k E _ _ _ T G _ j hm (fun t => (ω t).toAdd) D)
    (x' : D'.Apartment)
    (hx' : ∀ τ : E ≃ₐ[K] E,
      RootFunctionFamily.galoisAction K E T_K G_K τ x'.val = x'.val)
    {φ : RootFunctionFamily S G_K} (hφ : φ.IsFixedOnRestrictedCharacters (T := T) s)
    (hmatch : ∀ (a : characterLattice S) (g : rationalPoints G_K),
      @torusRestrictedRootFunctionFamily E _ ((CommGroupScheme.baseChange c).obj S)
        T_KE G_KE j_KE affineIterated hm' x'.val smoothIterated
        (hs.1.1.baseChange c) hTKE hOppTower x'.isValuation
        ((CommGroupScheme.baseChange c).map s) (characterLattice.baseChange c S a)
        (rationalExtend K E G_K g) = φ a g)
    (σ : E ≃ₐ[k] E) :
    let ξ := @RootFunctionFamily.transportEquiv E _ T_KE T_E G_KE G_E
      (e).symm (p).symm x'.val
    RootFunctionFamily.galoisAction k E T G σ ξ = ξ := by
  intro ξ
  let x := D'.apartmentTransportEquiv (e).symm (p).symm (hrev) x'
  change RootFunctionFamily.galoisAction k E T G σ x.val = x.val
  have hval : RootFunctionFamily.transportEquiv e p x.val = x'.val :=
    @transportEquiv_inverse_cancel E _ T_E T_KE G_E G_KE e p x'.val
  have hx (τ : E ≃ₐ[K] E) :
      RootFunctionFamily.galoisAction k E T G (τ.restrictScalars k) x.val = x.val := by
    apply (RootFunctionFamily.galoisAction_tower_fixed_iff k K E T G τ x.val).mp
    rw [hval]
    exact hx' τ
  exact KPApartmentData.galoisFixed_of_intermediate_restriction hs hfactor hT hTE hTKE
    hOpp hOppTower ω hω _ (hstable _) x hx hφ (fun a g =>
      (towerRestriction_eval hs.1.1 hTE hTKE hOpp hOppTower x.isValuation hval
        x'.isValuation a g).trans (hmatch a g)) σ

end Langlands.Geometry.Building
