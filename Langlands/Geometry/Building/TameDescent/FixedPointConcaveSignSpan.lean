import Langlands.Geometry.Building.KPConcaveRootCollection
import Langlands.Geometry.Building.TameDescent.FixedPointConcaveModel
import Langlands.Geometry.Building.TameDescent.FixedPointRestrictionRay
import Langlands.Geometry.Building.TameDescent.RestrictedRootRayProduct
import Langlands.GroupScheme.Rational.RootSubgroupFixedByEndomorphism
import Langlands.GroupScheme.Rational.RootSubgroupMultipleInclusion
import Langlands.GroupScheme.Torus.CharacterPullbackAnnihilator

/-! # Fixed points in one concave sign span -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot Langlands.LocalGalois.Separable
open Langlands.GroupScheme.RelativeRoot.CentralExtension

namespace Langlands.Geometry.Building.MaximalUnramified

/-- The preimage of an upper concave sign span is contained in the lower
Moy–Prasad group. The sign is specified by the lower cocharacter. -/
def FixedPointConcaveSignSpanStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (H G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom]
    (Θ : Type u) [Group Θ] [Finite Θ] [IsCyclic Θ], ¬ ringChar 𝓀[F] ∣ Nat.card Θ →
    ∀ (θ : Θ →* Aut H) (c : G ⟶ H), IsFixedPointRepresentation θ c →
    ∀ (BG : BuildingData F G) (hZG : IsTorus BG.centralizer.Z) (BH : BuildingData F H)
      (ρ : Θ →* Equiv.Perm BH.ReducedBuilding),
      IsThetaBuildingAction F θ BH ρ →
    ∀ emb : BG.ReducedBuilding → BH.ReducedBuilding,
      IsFixedPointEmbedding BG BH c ρ emb →
    ∀ (h : rationalPoints H) (q : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment),
      CommGroupScheme.groupHom q ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c →
      (∀ y : BG.Apartment, emb (BG.apartmentMap y) = h • BH.apartmentMap (a y)) →
      (∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i) →
    ∀ (x : BG.Apartment) (f : characterLattice BG.S → DepthIndex),
      KPApartmentData.IsDepthConcave (i := BG.i) f →
    ∀ ν : cocharacterLattice BG.S,
      (BH.concaveRootSpan (a x) (fun b => f (q ≫ b)) (positiveRelativeRoots BH.i (ν ≫ q))).comap
        (rationalPoints.map (c ≫ (H.innerIso h).inv)) ≤ BG.depthMoyPrasad hZG x f

set_option maxHeartbeats 2700000 in
theorem fixedPointConcaveSignSpan : FixedPointConcaveSignSpanStatement.{u} := by
  intro F _ _ _ _ H G _ _ Θ _ _ _ hn θ c hc BG hZG BH ρ hρ emb hemb h q a htor ha hroots x f hf ν
  classical
  let : Smooth G.X.hom := BG.isConnectedReductive.smooth
  let : Smooth H.X.hom := BH.isConnectedReductive.smooth
  let I := H.innerIso h
  let j := c ≫ I.inv
  let M := rationalPoints.map j
  let Q := CommGroupScheme.groupHom q ≫ BH.i
  let E := conjugatedFixedPointAction θ h
  let ξ := ν ≫ q
  let φ := fun b : characterLattice BH.S => f (q ≫ b)
  have hS := BG.isMaximalSplitTorus.isSplitSubtorus.1
  have hT := BH.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨n, α, hαinj, hα⟩ := exists_fin_enumeration_indivisiblePositiveRoots BG.i ν
    (hS.finite_relativeRoots BG.i)
  have hαmem (r : Fin n) : α r ∈ indivisiblePositiveRoots BG.i ν := hα ▸ Set.mem_range_self r
  let β (r : Fin n) : relativeRoots BG.i := ⟨α r, (hαmem r).1.1⟩
  let Ψ (r : Fin n) : Set (characterLattice BH.S) :=
    {b | b ∈ positiveRelativeRoots BH.i ξ ∧ q ≫ b ∈ cyclicTail (α r) 1}
  let U (r : Fin n) := BH.concaveRootSpan (a x) φ (Ψ r)
  have hcover (b : characterLattice BH.S) (hb : b ∈ positiveRelativeRoots BH.i ξ) :
      ∃ r, b ∈ Ψ r := by
    have hpos : 0 < latticePairing BG.S (q ≫ b) ν := by
      change 0 < latticePairing BG.S (characterLattice.precompose q b) ν
      rw [characterLattice.pairing_precompose q b ν]
      exact hb.2
    obtain ⟨d, hd, hbd⟩ := exists_indivisiblePositiveRoot_ray BG.i ν (hroots b hb.1) hpos
    obtain ⟨r, hr⟩ : d ∈ Set.range α := hα.symm ▸ hd
    exact ⟨r, hb, hr.symm ▸ hbd⟩
  have hprod := BuildingData.range_orderedConcaveRootSpans_eq F H BH (a x) φ
    (hf.pullback q hroots) ξ n Ψ (fun _ _ hb => hb.1) hcover
  have hspan (r : Fin n) : U r ≤
      BH.concaveRootSpan (a x) φ {b | q ≫ b ∈ cyclicTail (α r) 1} :=
    BH.concaveRootSpan_mono (a x) φ (fun _ hb => hb.2)
  let J (r : Fin n) := rootGroupPoints Q (α r)
  have hJ (r : Fin n) : U r ≤ J r := by
    refine (hspan r).trans ?_
    change BH.concaveRootSpan (a x) (fun b => f (q ≫ b))
      {b | q ≫ b ∈ cyclicTail (β r).val 1} ≤ rootGroupPoints Q (β r).val
    rw [concaveRootSpan_restrictionRay_eq_sup BG BH q hroots (β r) (a x) f hf]
    have hb := (β r).property.1
    have hb₂ : (2 : ℕ) • (β r).val ≠ 0 := hS.nsmul_ne_zero hb (by decide)
    exact sup_le (BH.apartment.torusRestrictedDepthFiltration_le_rootGroupPoints (a x) q _ hS hT hb _)
      ((BH.apartment.torusRestrictedDepthFiltration_le_rootGroupPoints (a x) q _ hS hT hb₂ _).trans
        (double_subgroup_le Q (β r).val (Over.mk (𝟙 _))))
  have hEmb : IsFixedPointRepresentation E j := hc.conjugated h
  have ht : Q = BG.i ≫ j := by
    have ht' := congrArg (fun z : BG.S.toGrp ⟶ H => z ≫ I.inv) htor
    simpa only [Q, j, I, Category.assoc, Iso.hom_inv_id, Category.comp_id] using ht'
  have hQ (s : Θ) : Q ≫ (E s).asIso.hom = Q := by
    rw [ht, Category.assoc, hEmb.comp_action s]
  have hinj : Function.Injective (orderedProduct fun r => (J r).subtype) :=
    orderedRestrictedRootRayProduct_injective F G H BG BH q hroots ν n α hαinj hα
  intro g hg
  change M g ∈ (BH.concaveRootSpan (a x) φ (positiveRelativeRoots BH.i ξ) :
    Set (rationalPoints H)) at hg
  rw [← hprod] at hg
  obtain ⟨v, hv⟩ := hg
  change orderedProduct (fun r => (U r).subtype) v = M g at hv
  let z (r : Fin n) : J r := ⟨(v r).val, hJ r (v r).property⟩
  have hz : orderedProduct (fun r => (J r).subtype) z = M g := hv
  have hgfix (s : Θ) : rationalPoints.map (E s).asIso.hom (M g) = M g :=
    (hEmb.2 _ _).mp ⟨g, rfl⟩ s
  have hfix (r : Fin n) (s : Θ) : rationalPoints.map (E s).asIso.hom (v r).val = (v r).val := by
    let z' (r : Fin n) : J r :=
      ⟨rationalPoints.map (E s).asIso.hom (z r).val,
        comp_mem_subgroup_of_fixes_torus Q (E s).asIso.hom (hQ s) (α r) (z r).property⟩
    have hzz : z' = z := by
      apply hinj
      calc
        orderedProduct (fun r => (J r).subtype) z' =
            rationalPoints.map (E s).asIso.hom (orderedProduct (fun r => (J r).subtype) z) := by
          simp only [orderedProduct, map_list_prod, List.map_ofFn, Function.comp_def, z', Subgroup.subtype_apply]
        _ = orderedProduct (fun r => (J r).subtype) z := by rw [hz, hgfix]
    exact congrArg (fun w : ∀ r, J r => (w r).val) hzz
  have hlift (r : Fin n) : ∃ v' : rationalPoints G, M v' = (v r).val :=
    (hEmb.2 _ _).mpr (hfix r)
  choose v' hv' using hlift
  have hgprod : (List.ofFn v').prod = g := by
    let : Mono j.hom.hom := hEmb.1
    apply (cancel_mono j.hom.hom).mp
    change M ((List.ofFn v').prod) = M g
    simpa only [orderedProduct, Subgroup.subtype_apply, map_list_prod,
      List.map_ofFn, Function.comp_def, hv'] using hv
  rw [← hgprod]
  apply Subgroup.list_prod_mem
  intro y hy
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hy
  apply fixedPointRestrictionRay F H G Θ hn θ c hc BG hZG BH ρ hρ emb hemb h q a
    htor ha hroots x f hf (β r)
  change M (v' r) ∈ BH.concaveRootSpan (a x) φ {b | q ≫ b ∈ cyclicTail (α r) 1}
  rw [hv']
  exact hspan r (v r).property

end Langlands.Geometry.Building.MaximalUnramified
