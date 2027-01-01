import Langlands.Geometry.Building.TameDescent.TameLiftedEmbeddingProof
import Langlands.Geometry.Building.TameDescent.SplitTameWeilEmbedding
import Langlands.Geometry.Building.TameDescent.TameLiftedGroupsSplit
import Langlands.Geometry.Building.TameDescent.LiftedGroupStabilityProof
import Langlands.Geometry.Building.TameDescent.SplitWeilTorusDepthProof
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Positive-depth descent in unramified lifts over a tame splitting extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building
namespace SplitLiftedGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 680000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000

private theorem inner_comp {E : Type u} [Field E]
    {Q J : GroupScheme (Spec (CommRingCat.of E))} (f : Q ≅ J)
    (h : rationalPoints Q) (X : Subgroup (rationalPoints Q)) :
    X.map (rationalPoints.map (Q.innerIso h ≪≫ f).hom) =
      (X.map (MulAut.conj h).toMonoidHom).map (rationalPoints.map f.hom) := by
  rw [Subgroup.map_map, ← rationalPoints_map_innerIso, Iso.trans_hom]
  apply congrArg (fun u => X.map u)
  ext y : 1
  exact rationalPoints.map_comp_apply _ _ _

private theorem conj_product {G : Type*} [Group G] (g h : G) (X : Subgroup G) :
    (X.map (MulAut.conj (h⁻¹ * g)).toMonoidHom).map (MulAut.conj h).toMonoidHom =
      X.map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.map_map]
  apply congrArg (fun u => X.map u)
  ext y : 1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

variable (F l : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l

private theorem same_point {Q : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom Q.X.hom]
    (C : MaximalUnramified.BuildingData l Q) (hZ : IsTorus C.centralizer.Z)
    (g h : rationalPoints Q) (x z : C.Apartment)
    (he : g • C.apartmentMap x = h • C.apartmentMap z) (r : ℝ≥0) :
    (C.minimalCongruentMoyPrasad hZ z r).map (MulAut.conj h).toMonoidHom =
      (C.minimalCongruentMoyPrasad hZ x r).map (MulAut.conj g).toMonoidHom := by
  have hz : C.apartmentMap z = (h⁻¹ * g) • C.apartmentMap x := by
    rw [mul_smul, he, inv_smul_smul]
  rw [← C.minimalCongruentMoyPrasad_map_conj hZ _ _ _ hz r, conj_product]

variable [Algebra (inertiaFixedField F) (inertiaFixedField l)]
  (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom G.X.hom]
  (Q : GroupScheme (Spec (CommRingCat.of (inertiaFixedField l)))) [IsAffineHom Q.X.hom]

private theorem at_lift (f : Q ≅ baseChanged K L G)
    (B : MaximalUnramified.BuildingData F G) (hZB : IsTorus B.centralizer.Z)
    (C : MaximalUnramified.BuildingData l Q) (hZC : IsTorus C.centralizer.Z)
    (g : rationalPoints G) (x : B.Apartment) (h : rationalPoints Q) (z : C.Apartment)
    (v : rationalPoints Q) (w : C.Apartment)
    (he : v • C.apartmentMap w = h • C.apartmentMap z)
    (r s : ℝ≥0)
    (hc : let M := (B.minimalCongruentMoyPrasad hZB x r).map (MulAut.conj g).toMonoidHom
          let N := ((C.minimalCongruentMoyPrasad hZC w s).map (MulAut.conj v).toMonoidHom).map
            (rationalPoints.map f.hom)
          N.comap (rationalExtend K L G) = M) :
    let M := (B.minimalCongruentMoyPrasad hZB x r).map (rationalPoints.map (G.innerIso g).hom)
    let N := (C.minimalCongruentMoyPrasad hZC z s).map
      (rationalPoints.map (Q.innerIso h ≪≫ f).hom)
    N.comap (rationalExtend K L G) = M := by
  dsimp only
  rw [inner_comp f, same_point l C hZC v h w z he, rationalPoints_map_innerIso]
  exact hc

variable [FiniteDimensional (inertiaFixedField F) (inertiaFixedField l)]
  [IsGalois (inertiaFixedField F) (inertiaFixedField l)]
  [IsCyclic (inertiaFixedField l ≃ₐ[inertiaFixedField F] inertiaFixedField l)]

private theorem upper_depth (d : ℕ) (hd : 0 < d)
    (ht : ¬ ringChar 𝓀[F] ∣ Module.finrank K L)
    (hord : ∀ a : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
        (Units.map (algebraMap K L).toMonoidHom a) =
      (d : ℝ) * IntegerValuation.order (MaximalUnramified.valuation F) a)
    (hinv : ∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (MaximalUnramified.valuation l)
      (Units.map σ.toMonoidHom x) = IntegerValuation.order (MaximalUnramified.valuation l) x)
    (htor : ∀ (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
        [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T.toGrp)
        (_hs : IsSplitTorus T.toGrp)
        (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
        (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
        (r : ℝ≥0), 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map j.hom)).map
          (weilRationalPointsEquiv K L T.toGrp).toMonoidHom =
        minimalCongruentPoints l T hT (d * r))
    (hG : IsConnectedReductive G) (hsplit : HasSplitMaximalTorus (baseChanged K L G))
    (f : Q ≅ baseChanged K L G)
    (B : MaximalUnramified.BuildingData F G) (hZB : IsTorus B.centralizer.Z)
    (C : MaximalUnramified.BuildingData l Q) (hZC : IsTorus C.centralizer.Z)
    (ρ : (L ≃ₐ[K] L) →* Equiv.Perm C.ReducedBuilding)
    (hρ : ∀ σ : L ≃ₐ[K] L, ∃ (t : rationalPoints Q) (a : C.Apartment ≃ᵃ[ℝ] C.Apartment),
      C.apartment.IsChartIso C.apartment ((rationalPoints.map f.inv).comp
        ((rationalConjugate K L G σ).toMonoidHom.comp (rationalPoints.map f.hom))) t a (ρ σ))
    (g : rationalPoints G) (x : B.Apartment) (h : rationalPoints Q) (z : C.Apartment)
    (hc : ∀ I : B.ReducedBuilding → C.ReducedBuilding, Function.Injective I →
      (∀ (g : rationalPoints G) y, I (g • y) =
        rationalPoints.map f.inv (rationalExtend K L G g) • I y) →
      Set.range I = {y | ∀ σ, ρ σ y = y} →
      LiftComparison.MapsCharts B.apartment C.apartment I →
      I (g • B.apartmentMap x) = h • C.apartmentMap z)
    (r : ℝ≥0) (hr : 0 < r) :
    let M := (B.minimalCongruentMoyPrasad hZB x r).map (rationalPoints.map (G.innerIso g).hom)
    let N := (C.minimalCongruentMoyPrasad hZC z (d * r)).map
      (rationalPoints.map (Q.innerIso h ≪≫ f).hom)
    N.comap (rationalExtend K L G) = M := by
  obtain ⟨I, hi, he, him, ha⟩ :=
    TameWeil.embeddingSplit F l d hd ht hord hinv htor G hG hsplit Q f B hZB C hZC ρ hρ
  have hi' := hc I hi he him (by
    intro u
    obtain ⟨v, a, h₁, _⟩ := ha u
    exact ⟨v, a, h₁⟩)
  obtain ⟨v, a, h₁, h₂⟩ := ha g
  exact at_lift F l G Q f B hZB C hZC g x h z v (a x) ((h₁ x).symm.trans hi') r (d * r) (h₂ x r hr).1

section LocalPoints

variable [Algebra F l] (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
  {P : ParahoricBuildingData H} {t : P.UnramifiedComparisonTorus} (A : t.ApartmentLift)
  {R : ParahoricBuildingData (baseChanged F l H)} {t' : R.UnramifiedComparisonTorus}
  (D : t'.ApartmentLift)

private theorem compare_at_iso (d : ℕ) (hd : 0 < d)
    (ht : ¬ ringChar 𝓀[F] ∣ Module.finrank K L)
    (hord : ∀ a : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
        (Units.map (algebraMap K L).toMonoidHom a) =
      (d : ℝ) * IntegerValuation.order (MaximalUnramified.valuation F) a)
    (htor : ∀ (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
        [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T.toGrp)
        (_hs : IsSplitTorus T.toGrp)
        (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
        (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
        (r : ℝ≥0), 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map j.hom)).map
          (weilRationalPointsEquiv K L T.toGrp).toMonoidHom =
        minimalCongruentPoints l T hT (d * r))
    (hsplit : HasSplitMaximalTorus (baseChanged F l H))
    (emb : P.ReducedBuilding → R.ReducedBuilding)
    (g : rationalPoints H) (x : P.Apartment) (h : rationalPoints (baseChanged F l H))
    (z : R.Apartment) (hz : emb (g • P.apartmentMap x) = h • R.apartmentMap z)
    (r : ℝ≥0) (hr : 0 < r)
    (f : baseChanged l L (baseChanged F l H) ≅ baseChanged K L (baseChanged F K H))
    (hc :
      (∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (MaximalUnramified.valuation l)
          (Units.map σ.toMonoidHom x) = IntegerValuation.order (MaximalUnramified.valuation l) x) ∧
      ∃ τ : (L ≃ₐ[K] L) →* Equiv.Perm D.buildingData.ReducedBuilding,
        (∀ σ : L ≃ₐ[K] L, ∃ (t : rationalPoints (baseChanged l L (baseChanged F l H)))
          (a : D.buildingData.Apartment ≃ᵃ[ℝ] D.buildingData.Apartment),
          D.buildingData.apartment.IsChartIso D.buildingData.apartment
            ((rationalPoints.map f.inv).comp
              ((rationalConjugate K L (baseChanged F K H) σ).toMonoidHom.comp
                (rationalPoints.map f.hom))) t a (τ σ)) ∧
        ∀ I : A.buildingData.ReducedBuilding → D.buildingData.ReducedBuilding,
          Function.Injective I →
          (∀ (g : rationalPoints (baseChanged F K H)) y, I (g • y) =
            rationalPoints.map f.inv (rationalExtend K L (baseChanged F K H) g) • I y) →
          Set.range I = {y | ∀ σ, τ σ y = y} →
          (∀ g : rationalPoints (baseChanged F K H),
            ∃ (h : rationalPoints (baseChanged l L (baseChanged F l H)))
              (a : A.buildingData.Apartment →ᵃ[ℝ] D.buildingData.Apartment),
              ∀ x, I (g • A.buildingData.apartmentMap x) = h • D.buildingData.apartmentMap (a x)) →
          ∀ y, I (A.buildingMap y) = D.buildingMap (emb y)) :
    let M := (A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) r).map
      (rationalPoints.map ((baseChanged F K H).innerIso (rationalExtend F K H g)).hom)
    let N := (D.buildingData.minimalCongruentMoyPrasad D.centralizer_isTorus (D.e z) (d * r)).map
      (rationalPoints.map ((baseChanged l L (baseChanged F l H)).innerIso
        (rationalExtend l L (baseChanged F l H) h) ≪≫ f).hom)
    N.comap (rationalExtend K L (baseChanged F K H)) = M := by
  obtain ⟨hinv, τ, hτ, hcomp⟩ := hc
  refine upper_depth F l (baseChanged F K H) (baseChanged l L (baseChanged F l H))
    d hd ht hord hinv htor A.buildingData.isConnectedReductive
    (TameWeil.split_of_baseChange_iso R.isConnectedReductive hsplit f) f
    A.buildingData A.centralizer_isTorus D.buildingData D.centralizer_isTorus τ hτ
    (rationalExtend F K H g) (A.e x) (rationalExtend l L (baseChanged F l H) h) (D.e z) ?_ r hr
  intro I hi hsmul him hchart
  have hy := hcomp I hi hsmul him hchart (g • P.apartmentMap x)
  rw [hz, A.buildingMap_smul, D.buildingMap_smul, A.buildingMap_apartmentMap,
    D.buildingMap_apartmentMap] at hy
  exact hy

end LocalPoints

end SplitLiftedGroups

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000

private theorem apply_at_iso {X : Sort*} (p q r : X → Prop) (x : X) (e : p = q)
    (h : ∀ f, q f → r f) (hp : p x) : r x := h x (e ▸ hp)

open Lean Meta Elab Tactic in
/-- Use the split torus depth theorem only for the upper centralizer in the Weil chart.
The stability comparison holds independently at the fixed upper point. -/
theorem tameLiftedGroupsSplit_of_splitWeilTorusDepth (htorus : SplitWeilTorusDepthStatement.{u}) :
    TameLiftedGroupsSplitStatement.{u} := by
  intro 𝔅 h𝔅 _ F _ _ _ _ l _ _ _ _ _ _ _ hv e he ht K L _ _ _ _ _ _ _ hrank hord G _ hG
    hsplit ρ hρ emb hj P Q t A t' B g x h z hz r hr
  refine ⟨?_, ?_⟩
  · have hepos : 0 < e := hrank ▸ Module.finrank_pos (R := K) (M := L)
    have ht' : ¬ ringChar 𝓀[F] ∣ Module.finrank K L := hrank.symm ▸ ht
    have hc := tameLiftedEmbedding 𝔅 h𝔅 F l e G hG ρ hρ emb hj t A t' B
    have htor := htorus F l hv e he ht hrank hord
    have hm := SplitLiftedGroups.compare_at_iso F l G A B e hepos ht' hord htor hsplit
      emb g x h z hz r hr
    -- Keep the tower isomorphism abstract in the two predicates while applying `hc`.
    run_tac withMainContext do
      let hc ← getLocalDeclFromUserName `hc
      let hm ← getLocalDeclFromUserName `hm
      let .letE _ tx tv tb _ := (← instantiateMVars hc.type).consumeMData
        | throwError "expected comparison with a tower isomorphism"
      let .forallE _ hx body _ := (← instantiateMVars hm.type).consumeMData
        | throwError "expected comparison parameter"
      let .forallE _ hb conclusion _ := body.consumeMData
        | throwError "expected comparison hypothesis"
      let p := mkLambda `f .default tx tb
      let q := mkLambda `f .default hx hb
      let r := mkLambda `f .default hx (conclusion.lowerLooseBVars 1 1)
      let u ← getLevel hx
      let pr := mkApp8 (mkConst ``apply_at_iso [u]) hx p q r tv (← mkEqRefl p) hm.toExpr hc.toExpr
      (← getMainGoal).assign pr
  · have hfix : ∀ τ, ρ τ (h • Q.apartmentMap z) = h • Q.apartmentMap z :=
      (Set.ext_iff.mp hj.range_eq _).mp ⟨_, hz⟩
    exact liftedGroupStability 𝔅 h𝔅 F l hv G hG ρ hρ t' B h z hfix (e * r)

/-- Positive-depth comparison in the two lifts when the local upper group
admits a split maximal torus. -/
theorem tameLiftedGroupsSplit : TameLiftedGroupsSplitStatement.{u} :=
  tameLiftedGroupsSplit_of_splitWeilTorusDepth splitWeilTorusDepth

end Langlands.Geometry.Building
