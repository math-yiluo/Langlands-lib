import Langlands.Geometry.Building.TameDescent.TameWeilEmbeddingProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # The scaled Weil embedding for a split upper group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building
namespace TameWeil

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000


open private centralizerIso hasBuilding alongIso pullAction conjMap transfer unitData from
  Langlands.Geometry.Building.TameDescent.TameWeilEmbeddingProof

/-- Transport a split maximal torus along a field extension and a change of presentation. -/
theorem split_of_baseChange_iso {k E : Type u} [Field k] [Field E] [Algebra k E]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (hs : HasSplitMaximalTorus G)
    {J : GroupScheme (Spec (CommRingCat.of E))} (f : baseChanged k E G ≅ J) :
    HasSplitMaximalTorus J := by
  obtain ⟨T, i, hT, hi⟩ := hs
  have : Smooth G.X.hom := hG.smooth
  exact ⟨(CommGroupScheme.baseChange (baseMap k E)).obj T, _, hT.baseChange (baseMap k E),
    ((maximalTorusBaseChange k E G T i hi.1 hi.2.1).mp hi).comp_iso f⟩

/-- For a split reductive group the centralizer of every maximal split torus is split. -/
theorem split_centralizer {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (hs : HasSplitMaximalTorus G)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    (hi : IsMaximalSplitTorus i) (C : CentralizerDatum i) : IsSplitTorus C.Z := by
  obtain ⟨T, t, hT, ht⟩ := hs
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy k G hG).1 S T i t hi
    (ht.isMaximalSplitTorus hT)
  have hm : IsMaximalTorus i :=
    (IsMaximalTorus.comp_iso_iff i (G.innerIso g)).mp (he.symm ▸ ht.iso_comp e)
  have hrep : (torusCentralizer i).IsRepresentedBy i :=
    ⟨hi.isSplitSubtorus.2.mono_overHom, (maximalTorusCentralizer k G hG S i hm).symm⟩
  exact hi.isSplitSubtorus.1.of_iso (hrep.isoOfIsRepresentedBy C.isRepresentedBy).symm

open MaximalUnramified
open AffineRootSystem

section Scaled

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l]

local notation "K" => UnramifiedClosure F
local notation "L" => UnramifiedClosure l

variable [Algebra (UnramifiedClosure F) (UnramifiedClosure l)]
  [FiniteDimensional (UnramifiedClosure F) (UnramifiedClosure l)]

private theorem scaledSplit [IsGalois K L] (d : ℕ) (hd : 0 < d)
    (hord : ∀ a : Kˣ, IntegerValuation.order (valuation l)
        (Units.map (algebraMap K L).toMonoidHom a) =
      (d : ℝ) * IntegerValuation.order (valuation F) a)
    (hinv : ∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (valuation l)
      (Units.map σ.toMonoidHom x) = IntegerValuation.order (valuation l) x)
    (htor : ∀ (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
        [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T.toGrp)
        (_hs : IsSplitTorus T.toGrp) (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
        (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
        (r : ℝ≥0), 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map j.hom)).map
          (weilRationalPointsEquiv K L T.toGrp).toMonoidHom =
        minimalCongruentPoints l T hT (d * r))
    (G : GroupScheme (Spec (CommRingCat.of L))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (hsplit : HasSplitMaximalTorus G) [IsAffineHom (weilRestriction K L G).X.hom]
    (A : BuildingData F (weilRestriction K L G)) (hZA : IsTorus A.centralizer.Z) :
    ∃ (D : BuildingData l G) (hZD : IsTorus D.centralizer.Z)
      (a : A.Apartment ≃ᵃ[ℝ] D.Apartment) (Φ : A.ReducedBuilding ≃ D.ReducedBuilding),
      (∀ g x, Φ (g • A.apartmentMap x) = weilRationalPointsEquiv K L G g • D.apartmentMap (a x)) ∧
      (∀ ψ : A.Apartment →ᵃ[ℝ] ℝ,
        (d : ℝ) • affineFunctionalTransport a ψ ∈ D.affineRoots ↔ ψ ∈ A.affineRoots) ∧
      ∀ x (r : ℝ≥0), 0 < r → (A.minimalCongruentMoyPrasad hZA x r).map
        (weilRationalPointsEquiv K L G).toMonoidHom = D.minimalCongruentMoyPrasad hZD (a x) (d*r) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  let i := weilEvaluatedTorus K L G A.i
  have hi := isMaximalSplitTorus_weilEvaluatedTorus K L G hG A.i A.isMaximalSplitTorus
  let := mono_of_isMaximalSplitTorus hi
  have hq := (unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit) l G hG
  obtain ⟨P, Z, hP⟩ := quasiSplitIntegerApartmentExistence L (valuation l)
    (valuation_surjective l) (valuationSubring_isHenselian l) G hq _ i hi
  let D : BuildingData l G := {
    isConnectedReductive := hG
    S := (CommGroupScheme.baseChange (baseMap K L)).obj A.S
    i := i
    isMaximalSplitTorus := hi
    apartment := P
    centralizer := Z
    isOmegaCompatible := hP }
  have hZD : IsTorus D.centralizer.Z :=
    isTorus_of_quasiSplit_torusCentralizer quasiSplitTorusCentralizerExistence
      maximalSplitTorusConjugacy hq hi Z.isRepresentedBy
  obtain ⟨a, Φ, hΦ, hroots, hsharp⟩ := integerWeilChart K L (valuation F) (valuation l) d
    (by exact_mod_cast hd) hord hinv G A Z P hP
  refine ⟨D, hZD, a, Φ, hΦ, hroots, ?_⟩
  intro x r hr
  have : IsAffine Z.Z.X.left := D.centralizerTorus_isAffine hZD
  have : IsAffineHom Z.Z.X.hom := isAffineHom_of_isAffine _
  have : Smooth Z.Z.X.hom := hZD.isConnectedReductive_of_fieldSplitting.smooth
  obtain ⟨j, hj⟩ := centralizerIso K L G A.i A.centralizer hZA Z hZD
  have : LocallyOfFiniteType (D.centralizerTorus hZD).X.hom :=
    inferInstanceAs (LocallyOfFiniteType Z.Z.X.hom)
  have hz : ((A.minimalCongruentTorusFiltration hZA r).map (rationalPoints.map j.hom)).map
      (weilRationalPointsEquiv K L Z.Z).toMonoidHom = D.minimalCongruentTorusFiltration hZD (d*r) :=
    htor (D.centralizerTorus hZD) hZD (split_centralizer hG hsplit hi Z)
      (A.centralizerTorus hZA) hZA j r hr
  rw [BuildingData.minimalCongruentMoyPrasad, BuildingData.minimalCongruentMoyPrasad,
    BuildingData.moyPrasadWith_eq_sup, BuildingData.moyPrasadWith_eq_sup, Subgroup.map_sup]
  congr 1
  · rw [BuildingData.torusImageWith, BuildingData.torusImageWith, ← hz,
      Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
    apply congrArg (fun f => Subgroup.map f (A.minimalCongruentTorusFiltration hZA r))
    ext z : 1
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    rw [← hj, rationalPoints.map_comp_apply]
    exact AffineWeil.rationalPointsEquiv_map K L Z.j _
  · rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact hsharp x r

end Scaled

open DatumTransport
open Langlands.TraceFormula.AdelicGroupAutomorphism

set_option maxHeartbeats 10000000 in
/-- The cyclic Weil construction with the positive-depth comparison needed only
for split tori over the upper field. -/
theorem embeddingSplit :
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l],
      let K : Type u := inertiaFixedField F
      let L : Type u := inertiaFixedField l
      ∀ [Algebra K L] [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)]
        (d : ℕ), 0 < d → ¬ ringChar 𝓀[F] ∣ Module.finrank K L →
        (∀ a : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
            (Units.map (algebraMap K L).toMonoidHom a) =
          (d : ℝ) * IntegerValuation.order (MaximalUnramified.valuation F) a) →
        (∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (MaximalUnramified.valuation l)
          (Units.map σ.toMonoidHom x) = IntegerValuation.order (MaximalUnramified.valuation l) x) →
      (∀ (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
        [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T.toGrp)
        (_hs : IsSplitTorus T.toGrp) (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
        (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
        (r : ℝ≥0), 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map j.hom)).map
          (weilRationalPointsEquiv K L T.toGrp).toMonoidHom =
        minimalCongruentPoints l T hT (d * r)) →
      ∀ (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
        (_hG : IsConnectedReductive G)
        (_hsplit : HasSplitMaximalTorus (baseChanged K L G))
        (Q : GroupScheme (Spec (CommRingCat.of L))) [IsAffineHom Q.X.hom]
        (f : Q ≅ baseChanged K L G)
        (B : MaximalUnramified.BuildingData F G) (hZB : IsTorus B.centralizer.Z)
        (C : MaximalUnramified.BuildingData l Q) (hZC : IsTorus C.centralizer.Z)
        (ρ : (L ≃ₐ[K] L) →* Equiv.Perm C.ReducedBuilding),
        (∀ σ : L ≃ₐ[K] L, ∃ (t : rationalPoints Q) (a : C.Apartment ≃ᵃ[ℝ] C.Apartment),
          C.apartment.IsChartIso C.apartment ((rationalPoints.map f.inv).comp
            ((rationalConjugate K L G σ).toMonoidHom.comp (rationalPoints.map f.hom))) t a (ρ σ)) →
      ∃ I : B.ReducedBuilding → C.ReducedBuilding, Function.Injective I ∧
        (∀ (g : rationalPoints G) y, I (g • y) =
          rationalPoints.map f.inv (rationalExtend K L G g) • I y) ∧
        Set.range I = {y | ∀ σ, ρ σ y = y} ∧
        ∀ g : rationalPoints G, ∃ (h : rationalPoints Q) (a : B.Apartment →ᵃ[ℝ] C.Apartment),
          (∀ x, I (g • B.apartmentMap x) = h • C.apartmentMap (a x)) ∧
          ∀ (x : B.Apartment) (r : ℝ≥0), 0 < r →
            let M := (B.minimalCongruentMoyPrasad hZB x r).map (MulAut.conj g).toMonoidHom
            let N := ((C.minimalCongruentMoyPrasad hZC (a x) (d * r)).map
              (MulAut.conj h).toMonoidHom).map (rationalPoints.map f.hom)
            N.comap (rationalExtend K L G) = M ∧
              ∀ σ : L ≃ₐ[K] L, N.map (rationalConjugate K L G σ).toMonoidHom = N := by
  intro F _ _ _ _ l _ _ _ _ K L _ _ _ _ d hd ht hord hinv htor G _ hG hsplit Q _ f B hZB C hZC ρ hρ
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : Algebra.IsSeparable K L := IsGalois.to_isSeparable
  let J := baseChanged K L G
  have hJ : IsConnectedReductive J := connectedReductiveFieldExtensionStatement K L G hG
  have : Smooth J.X.hom := hJ.smooth
  let H := weilRestriction K L J
  have : IsAffineHom H.X.hom := isAffineHom_weilGroup K L G
  let v := weilRationalPointsEquiv K L J
  let p := v.trans (pointsEquiv f).symm
  obtain ⟨θ, u, hRep, hθ, hu⟩ := unitData K L G
  obtain ⟨A, hZA⟩ := hasBuilding F H (isConnectedReductive_weilRestriction K L J hJ)
  obtain ⟨D, hZD, a, Φ, hΦ, ha, hMP⟩ := scaledSplit F l d hd hord hinv htor J hJ hsplit A hZA
  obtain ⟨c, b, Ψ, hΨ, hb, hc⟩ := alongIso f D hZD C hZC
  let E := Φ.trans Ψ
  let q := a.trans b
  have pv (y) : p y = rationalPoints.map f.inv (v y) := pointsEquiv_symm_apply f _
  have fp (y) : rationalPoints.map f.hom (p y) = v y := (pointsEquiv f).apply_symm_apply _
  have hE (g) (x) : E (g • A.apartmentMap x) = (p g * c) • C.apartmentMap (q x) := by
    rw [Equiv.trans_apply, hΦ, hΨ, pv]
    rfl
  have hq (ψ) : (d : ℝ) • affineFunctionalTransport q ψ ∈ C.affineRoots ↔ ψ ∈ A.affineRoots := by
    have h : (d : ℝ) • affineFunctionalTransport q ψ =
        affineFunctionalTransport b ((d : ℝ) • affineFunctionalTransport a ψ) := by
      rw [map_smul]
      rfl
    rw [h, ← hb]
    exact (affineFunctionalTransport b).injective.mem_set_image.trans (ha ψ)
  let τ := fun σ : L ≃ₐ[K] L => (rationalPoints.map f.inv).comp
    ((rationalConjugate K L G σ).toMonoidHom.comp (rationalPoints.map f.hom))
  have hp (σ) (y) : p (rationalPoints.map (θ σ).asIso.hom y) = τ σ (p y) := by
    rw [pv, hθ, MonoidHom.comp_apply, MonoidHom.comp_apply, fp, MulEquiv.coe_toMonoidHom]
  let ρ' := E.symm.permCongrHom.toMonoidHom.comp ρ
  have hρ' := pullAction A C θ ρ τ hρ p hp d c q E hE hq
  obtain ⟨I, hI, hIA⟩ := cyclicWeilDescent F L ht G hG θ u
    hRep hθ hu B hZB A hZA ρ' hρ'
  refine ⟨E ∘ I, E.injective.comp hI.injective, ?_, ?_, ?_⟩
  · intro g y
    obtain ⟨z, x, hz⟩ := A.exists_smul_apartmentMap (I y)
    simp only [Function.comp_apply, hI.equivariant]
    rw [← hz, ← mul_smul, hE, hE, map_mul, pv, hu, mul_assoc, mul_smul]
  · ext y
    have hy : y ∈ Set.range (E ∘ I) ↔ E.symm y ∈ Set.range I := by
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, (E.symm_apply_apply (I x)).symm⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (congrArg E hx).trans (E.apply_symm_apply y)⟩
    rw [hy, hI.range_eq]
    change (∀ σ, E.symm (ρ σ (E (E.symm y))) = E.symm y) ↔ ∀ σ, ρ σ y = y
    simp only [Equiv.apply_symm_apply, E.symm.injective.eq_iff]
  · intro g
    obtain ⟨z, m, hm, hx⟩ := hIA g
    refine ⟨p z * c, q.toAffineMap.comp m, fun x => ?_, ?_⟩
    · rw [Function.comp_apply, hm, hE]
      rfl
    intro x r hr
    have hx' := hx x r hr
    have hY : (C.minimalCongruentMoyPrasad hZC (q (m x)) (d*r)).map
        (MulAut.conj c).toMonoidHom =
        (A.minimalCongruentMoyPrasad hZA (m x) r).map p.toMonoidHom := by
      rw [show q (m x) = b (a (m x)) from rfl, hc, ← hMP _ r hr, Subgroup.map_map]
      exact congrArg (fun q => (A.minimalCongruentMoyPrasad hZA (m x) r).map q)
        (MonoidHom.ext fun y => (pv y).symm)
    exact transfer v (rationalPoints.map u) (rationalExtend K L G)
      (fun σ => rationalPoints.map (θ σ).asIso.hom)
      (fun σ => (rationalConjugate K L G σ).toMonoidHom) hu hθ _ _ _
      (conjMap p (rationalPoints.map f.hom) v fp _ _ c hY z) hx'.eq_comap hx'.stable

end TameWeil

end Langlands.Geometry.Building
