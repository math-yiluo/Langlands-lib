import Langlands.Geometry.Building.TameDescent.TameWeilEmbedding
import Langlands.Geometry.Building.TameDescent.CyclicWeilDescentProof
import Langlands.Geometry.Building.TameDescent.IntegerWeilChartProof
import Langlands.Geometry.Building.TameDescent.WeilCentralizerRestriction
import Langlands.Geometry.Building.TameDescent.RamifiedLieLattice
import Langlands.Geometry.Building.KPUnramifiedApartmentLift
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadTransport
import Langlands.GroupScheme.Rational.QuasiSplitCentralizerTorus

/-! # The cyclic embedding via the scaled Weil chart -/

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

section Centralizers

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  [IsGalois k l] [Infinite k] (G : GroupScheme (Spec (CommRingCat.of l)))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left]

local notation "H" => weilRestriction k l G

/-- On the evaluated torus, equality of rational centralizers gives equality of
closed subgroup functors by density, as in `exists_weilCentralizerIso`. -/
private theorem centralizerIso {S : CommGroupScheme (Spec (CommRingCat.of k))}
    (w : S.toGrp ⟶ H) (A : CentralizerDatum w) (hZH : IsTorus A.Z)
    (D : CentralizerDatum (weilEvaluatedTorus k l G w)) (hZL : IsTorus D.Z)
    [IsAffine D.Z.X.left] [IsAffineHom D.Z.X.hom] [LocallyOfFiniteType D.Z.X.hom] :
    ∃ eTor : A.Z ≅ weilRestriction k l D.Z,
      eTor.hom ≫ AffineWeil.map k l D.j = A.j := by
  let W := weilRestriction k l D.Z
  let p : W ⟶ H := AffineWeil.map k l D.j
  let eG := weilRationalPointsEquiv k l G
  let eZ := weilRationalPointsEquiv k l D.Z
  have hpc : IsClosedSubgroup p := isClosedSubgroup_weilMap k l D.j D.isClosedSubgroup
  have hpts (y : rationalPoints H) : y ∈ (torusCentralizer w).carrier _ ↔
      y ∈ (SubgroupFunctor.range p).carrier _ := by
    rw [torusCentralizer_carrier_base, ← mem_centralizerPoints_weilEvaluatedTorus_iff k l G,
      ← torusCentralizer_carrier_base, ← D.isRepresentedBy.2]
    change (∃ z, rationalPoints.map D.j z = eG y) ↔
      ∃ z, rationalPoints.map p z = y
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨eZ.symm z, eG.injective ?_⟩
      rw [AffineWeil.rationalPointsEquiv_map]
      exact (congrArg (rationalPoints.map D.j) (eZ.apply_symm_apply z)).trans hz
    · rintro ⟨z, hz⟩
      refine ⟨eZ z, ?_⟩
      exact (AffineWeil.rationalPointsEquiv_map k l D.j z).symm.trans (congrArg eG hz)
  have hr : IsConnectedReductive D.Z := hZL.isConnectedReductive_of_fieldSplitting
  have hW : IsConnectedReductive W := isConnectedReductive_weilRestriction k l _ hr
  have hZHr : IsConnectedReductive A.Z := hZH.isConnectedReductive_of_fieldSplitting
  have : Smooth (W).X.hom := hW.smooth
  have : Smooth A.Z.X.hom := hZHr.smooth
  have : IsReduced (W).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k
      (W).X.left (W).X.hom
  have : IsReduced A.Z.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k
      A.Z.X.left A.Z.X.hom
  have hDW := (ConnectedUnirationality.infinite_reductive_isUnirational
    torusUnirationality _ hW).hasDenseRationalPoints
  have hDH := (ConnectedUnirationality.infinite_reductive_isUnirational
    torusUnirationality _ hZHr).hasDenseRationalPoints
  have heq : SubgroupFunctor.range p = torusCentralizer w := by
    rw [← A.isRepresentedBy.2]
    refine le_antisymm (SubgroupFunctor.range_le_of_dense_rationalPoints hDW A.isClosedSubgroup ?_)
      (SubgroupFunctor.range_le_of_dense_rationalPoints hDH hpc ?_)
    · rw [A.isRepresentedBy.2]
      exact fun _ hy => (hpts _).mpr hy
    · rw [A.isRepresentedBy.2]
      exact fun _ hy => (hpts _).mp hy
  have : Mono p.hom.hom.left := IsClosedSubgroup.mono hpc
  have hp : (torusCentralizer w).IsRepresentedBy p := ⟨Over.mono_of_mono_left p.hom.hom, heq⟩
  exact ⟨A.isRepresentedBy.isoOfIsRepresentedBy hp, A.isRepresentedBy.isoOfIsRepresentedBy_hom_comp hp⟩

end Centralizers

open MaximalUnramified
open AffineRootSystem

section Scaled

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l]

local notation "K" => UnramifiedClosure F
local notation "L" => UnramifiedClosure l

private theorem hasBuilding (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) : ∃ B : BuildingData F G, IsTorus B.centralizer.Z := by
  have hq := (unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit) F G hG
  obtain ⟨S, i, _, _, hi, -⟩ := quasiSplitTorusCentralizerExistence K G hq
  let := mono_of_isMaximalSplitTorus hi
  obtain ⟨D, Z, hD⟩ := quasiSplitIntegerApartmentExistence K (valuation F)
    (valuation_surjective F) (valuationSubring_isHenselian F) G hq S i hi
  exact ⟨{ isConnectedReductive := hG, S := S, i := i, isMaximalSplitTorus := hi,
           apartment := D, centralizer := Z, isOmegaCompatible := hD },
    isTorus_of_quasiSplit_torusCentralizer quasiSplitTorusCentralizerExistence
      maximalSplitTorusConjugacy hq hi Z.isRepresentedBy⟩

variable [Algebra (UnramifiedClosure F) (UnramifiedClosure l)]
  [FiniteDimensional (UnramifiedClosure F) (UnramifiedClosure l)]

private theorem scaled [IsGalois K L] (d : ℕ) (hd : 0 < d)
    (hord : ∀ a : Kˣ, IntegerValuation.order (valuation l)
        (Units.map (algebraMap K L).toMonoidHom a) =
      (d : ℝ) * IntegerValuation.order (valuation F) a)
    (hinv : ∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (valuation l)
      (Units.map σ.toMonoidHom x) = IntegerValuation.order (valuation l) x)
    (htor : ∀ (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
        [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T.toGrp)
        (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
        (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
        (r : ℝ≥0), 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map j.hom)).map
          (weilRationalPointsEquiv K L T.toGrp).toMonoidHom =
        minimalCongruentPoints l T hT (d * r))
    (G : GroupScheme (Spec (CommRingCat.of L))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    [IsAffineHom (weilRestriction K L G).X.hom]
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
    htor (D.centralizerTorus hZD) hZD (A.centralizerTorus hZA) hZA j r hr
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

private theorem alongIso {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l]
    {G Q : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure l)))}
    [IsAffineHom G.X.hom] [IsAffineHom Q.X.hom] (f : Q ≅ G)
    (D : BuildingData l G) (hZD : IsTorus D.centralizer.Z)
    (C : BuildingData l Q) (hZC : IsTorus C.centralizer.Z) :
    ∃ (c : rationalPoints Q) (b : D.Apartment ≃ᵃ[ℝ] C.Apartment)
      (Ψ : D.ReducedBuilding ≃ C.ReducedBuilding),
      (∀ g x, Ψ (g • D.apartmentMap x) = (rationalPoints.map f.inv g * c) • C.apartmentMap (b x)) ∧
      transportedRoots b D.affineRoots = C.affineRoots ∧
      ∀ x r, (C.minimalCongruentMoyPrasad hZC (b x) r).map (MulAut.conj c).toMonoidHom =
        (D.minimalCongruentMoyPrasad hZD x r).map (rationalPoints.map f.inv) := by
  obtain ⟨t, e, he⟩ := (maximalSplitTorusConjugacy.{u} _ Q C.isConnectedReductive).1
    D.S C.S (D.i ≫ f.inv) C.i (D.isMaximalSplitTorus.comp_iso f.symm) C.isMaximalSplitTorus
  let s := CommGroupScheme.isoOfGroupIso e
  let f' := f.symm ≪≫ Q.innerIso t
  have hs : D.i ≫ f'.hom = CommGroupScheme.groupHom s.hom ≫ C.i := by
    rw [Iso.trans_hom, ← Category.assoc]
    exact he
  refine ⟨t⁻¹, D.apartmentComparison C s f' hs,
    (D.buildingComparison C s f' hs).trans (MulAction.toPerm t⁻¹), ?_,
    D.transportedRoots_apartmentComparison C s f' hs, ?_⟩
  · intro g x
    rw [Equiv.trans_apply, D.buildingComparison_smul, D.buildingComparison_apartmentMap,
      MulAction.toPerm_apply, ← mul_smul]
    congr 1
    rw [show f'.hom = f.inv ≫ (Q.innerIso t).hom from rfl, rationalPoints.map_comp_apply,
      rationalPoints_map_innerIso, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_assoc,
      inv_mul_cancel_left]
  · intro x r
    rw [← D.map_minimalCongruentMoyPrasad_comparison C s f' hs hZD hZC x r, Subgroup.map_map]
    apply congrArg (fun p => Subgroup.map p (D.minimalCongruentMoyPrasad hZD x r))
    ext g : 1
    rw [MonoidHom.comp_apply, show f'.hom = f.inv ≫ (Q.innerIso t).hom from rfl,
      rationalPoints.map_comp_apply, rationalPoints_map_innerIso]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

private theorem pullAction {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l]
    {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
    {Q : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure l)))} [IsAffineHom Q.X.hom]
    {Γ : Type u} [Group Γ] (A : BuildingData F H) (C : BuildingData l Q)
    (θ : Γ →* Aut H) (ρ : Γ →* Equiv.Perm C.ReducedBuilding)
    (τ : Γ → rationalPoints Q →* rationalPoints Q)
    (hρ : ∀ σ, ∃ (t : rationalPoints Q) (e : C.Apartment ≃ᵃ[ℝ] C.Apartment),
      C.apartment.IsChartIso C.apartment (τ σ) t e (ρ σ))
    (p : rationalPoints H ≃* rationalPoints Q)
    (hp : ∀ σ y, p (rationalPoints.map (θ σ).asIso.hom y) = τ σ (p y))
    (d : ℝ) (c : rationalPoints Q) (a : A.Apartment ≃ᵃ[ℝ] C.Apartment)
    (Φ : A.ReducedBuilding ≃ C.ReducedBuilding)
    (hΦ : ∀ g x, Φ (g • A.apartmentMap x) = (p g * c) • C.apartmentMap (a x))
    (ha : ∀ ψ, d • affineFunctionalTransport a ψ ∈ C.affineRoots ↔ ψ ∈ A.affineRoots) :
    IsThetaBuildingAction F θ A (Φ.symm.permCongrHom.toMonoidHom.comp ρ) := by
  intro σ
  obtain ⟨t, e, he⟩ := hρ σ
  let b := (a.trans e).trans a.symm
  refine ⟨p.symm (τ σ c * t * c⁻¹), b, ?_, ?_⟩
  · intro g x
    change Φ.symm (ρ σ (Φ (g • A.apartmentMap x))) = _
    apply Φ.injective
    rw [Equiv.apply_symm_apply, hΦ, he.map_smul_apartmentMap, hΦ, map_mul, map_mul,
      hp, MulEquiv.apply_symm_apply]
    have hb : a (b x) = e (a x) := a.apply_symm_apply _
    rw [hb, mul_assoc, mul_assoc, inv_mul_cancel_right]
  · ext ψ
    obtain ⟨ψ, rfl⟩ := (affineFunctionalTransport b).surjective ψ
    have hmem (χ : C.Apartment →ᵃ[ℝ] ℝ) :
        affineFunctionalTransport e χ ∈ C.affineRoots ↔ χ ∈ C.affineRoots := by
      exact (show affineFunctionalTransport e χ ∈ C.apartment.affineRoots ↔ _ from
        (congrArg (affineFunctionalTransport e χ ∈ ·) he.transportedRoots_eq.symm).to_iff.trans
          (affineFunctionalTransport e).injective.mem_set_image)
    have hb : d • affineFunctionalTransport a (affineFunctionalTransport b ψ) =
        affineFunctionalTransport e (d • affineFunctionalTransport a ψ) := by
      rw [map_smul]
      congr 1
      ext y
      change ψ (a.symm (e.symm (a (a.symm y)))) = ψ (a.symm (e.symm y))
      rw [a.apply_symm_apply]
    change affineFunctionalTransport b ψ ∈ transportedRoots b A.affineRoots ↔
      affineFunctionalTransport b ψ ∈ A.affineRoots
    rw [← ha (affineFunctionalTransport b ψ), hb, hmem, ha]
    exact (affineFunctionalTransport b).injective.mem_set_image

private theorem conjMap {H Q J : Type*} [Group H] [Group Q] [Group J]
    (p : H ≃* Q) (f : Q →* J) (v : H ≃* J) (hp : ∀ x, f (p x) = v x)
    (X : Subgroup H) (Y : Subgroup Q) (c : Q)
    (h : Y.map (MulAut.conj c).toMonoidHom = X.map p.toMonoidHom) (z : H) :
    (Y.map (MulAut.conj (p z * c)).toMonoidHom).map f =
      (X.map (MulAut.conj z).toMonoidHom).map v.toMonoidHom := by
  have h' : Y.map (MulAut.conj (p z * c)).toMonoidHom =
      (Y.map (MulAut.conj c).toMonoidHom).map (MulAut.conj (p z)).toMonoidHom := by
    rw [Subgroup.map_map]
    apply congrArg (fun q => Y.map q)
    ext y : 1
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  rw [h', h, Subgroup.map_map, Subgroup.map_map, Subgroup.map_map]
  apply congrArg (fun q => X.map q)
  ext x : 1
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv, hp]

private theorem transfer {H J G Γ : Type*} [Group H] [Group J] [Group G]
    (v : H ≃* J) (c : G →* H) (i : G →* J) (θ : Γ → H →* H) (τ : Γ → J →* J)
    (hc : ∀ g, v (c g) = i g) (hθ : ∀ σ y, v (θ σ y) = τ σ (v y))
    (M : Subgroup G) (X : Subgroup H) (N : Subgroup J)
    (h : N = X.map v.toMonoidHom) (hM : M = X.comap c) (hX : ∀ σ, X.map (θ σ) = X) :
    N.comap i = M ∧ ∀ σ, N.map (τ σ) = N := by
  rw [h, hM]
  constructor
  · ext x
    rw [Subgroup.mem_comap, Subgroup.mem_comap, ← hc]
    constructor
    · rintro ⟨y, hy, he⟩
      exact (v.injective he) ▸ (show y ∈ X from hy)
    · exact fun hy => ⟨_, hy, rfl⟩
  · intro σ
    have he : (τ σ).comp v.toMonoidHom = v.toMonoidHom.comp (θ σ) :=
      MonoidHom.ext fun y => (hθ σ y).symm
    rw [Subgroup.map_map, he, ← Subgroup.map_map, hX]

open Langlands.TraceFormula.AdelicGroupAutomorphism

private theorem unitData (K L : Type u) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    let J := baseChanged K L G
    let H := weilRestriction K L J
    let v := weilRationalPointsEquiv K L J
    ∃ (θ : (L ≃ₐ[K] L) →* Aut H) (u : G ⟶ H), IsFixedPointRepresentation θ u ∧
      (∀ σ y, v (rationalPoints.map (θ σ).asIso.hom y) = rationalConjugate K L G σ (v y)) ∧
      ∀ g, v (rationalPoints.map u g) = rationalExtend K L G g := by
  exact ⟨unitGaloisAutHom K L G, AffineWeil.unit K L G,
    isFixedPointRepresentation_unit K L G,
    WeilGaloisFixedPoints.rationalPointsEquiv_unitGaloisAction K L G,
    WeilGaloisFixedPoints.rationalPointsEquiv_unit K L G⟩

set_option maxHeartbeats 10000000 in
private theorem embedding : TameWeilEmbeddingStatement.{u} := by
  intro F _ _ _ _ l _ _ _ _ K L _ _ _ _ d hd ht hord hinv htor G _ hG Q _ f B hZB C hZC ρ hρ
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
  obtain ⟨D, hZD, a, Φ, hΦ, ha, hMP⟩ := scaled F l d hd hord hinv htor J hJ A hZA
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

/-- Positive-depth descent through the Weil chart, assuming the torus comparison. -/
theorem tameWeilEmbedding : TameWeilEmbeddingStatement.{u} := TameWeil.embedding

end Langlands.Geometry.Building
