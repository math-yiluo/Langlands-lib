import Langlands.Geometry.Building.KPConcaveMoyPrasadProduct
import Langlands.Geometry.Building.TameDescent.FixedPointWeightedRootStability
import Langlands.Geometry.Building.TameDescent.RestrictedRootDepthPower
import Langlands.GroupTheory.FixedProductLifting
import Langlands.GroupScheme.Rational.RootSubgroupCentrality
import Langlands.GroupScheme.Rational.SemigroupCommutatorProof
import Langlands.GroupScheme.Rational.SemigroupRealizationProof
import Langlands.GroupScheme.Rational.CyclicRootFunctorComparisonProof
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # The Moy–Prasad comparison on one positive restriction ray -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (BG : BuildingData F G) (BH : BuildingData F H)
  (q : BG.S ⟶ BH.S)
  (hroots : ∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i)
  (α : relativeRoots BG.i)

include hroots in
private theorem restrictionMultiple_eq_one_or_two
    {b : characterLattice BH.S} (hb : b ∈ relativeRoots BH.i)
    {m : ℕ} (hm : q ≫ b = m • α.val) : m = 1 ∨ m = 2 := by
  let : Smooth G.X.hom := BG.isConnectedReductive.smooth
  let hE : RelativeRoot.HasOppositeFactorPairs BG.i := fun b hb g hg hg1 =>
    ((rootRankOneFactorization (UnramifiedClosure F) G BG.isConnectedReductive
      BG.S BG.i BG.isMaximalSplitTorus) b hb g hg hg1).1.exists
  exact hE.eq_one_or_two_of_nsmul_mem BG.i BG.isMaximalSplitTorus.isSplitSubtorus.1
    (hm ▸ hroots b hb)

include hroots in
private theorem restrictionDoubleMultiple_eq_one
    {b : characterLattice BH.S} (hb : b ∈ relativeRoots BH.i)
    {m : ℕ} (hm : q ≫ b = m • (2 • α.val)) : m = 1 := by
  have hm' : q ≫ b = (2 * m) • α.val := hm.trans (mul_nsmul α.val 2 m).symm
  have := restrictionMultiple_eq_one_or_two BG BH q hroots α hb hm'
  omega

include hroots in
private theorem three_le_not_mem_restrictedRoots (m : ℕ) (hm : 3 ≤ m) :
    m • α.val ∉ relativeRoots (CommGroupScheme.groupHom q ≫ BH.i) := by
  let : Smooth H.X.hom := BH.isConnectedReductive.smooth
  intro hroot
  obtain ⟨-, b, hb, hres⟩ := (mem_roots_comp_iff
    BH.isMaximalSplitTorus.isSplitSubtorus.1 BG.isMaximalSplitTorus.isSplitSubtorus.1
    q BH.i _).mp hroot
  have := restrictionMultiple_eq_one_or_two BG BH q hroots α hb hres
  omega

set_option maxHeartbeats 1500000 in
include hroots in
/-- The selected upper span over one lower positive ray is the join of the
weighted root terms at the depth of the root and of its double. -/
theorem concaveRootSpan_restrictionRay_eq_sup
    (y : BH.Apartment) (f : characterLattice BG.S → DepthIndex)
    (hf : KPApartmentData.IsDepthConcave (i := BG.i) f) :
    BH.concaveRootSpan y (fun b => f (q ≫ b)) {b | q ≫ b ∈ RelativeRoot.cyclicTail α.val 1} =
      BH.apartment.torusRestrictedDepthFiltration y q α.val (f α) ⊔
        BH.apartment.torusRestrictedDepthFiltration y q (2 • α.val) (f (2 • α.val)) := by
  have hgen (b : characterLattice BH.S) (hb : b ∈ relativeRoots BH.i)
      (hres : q ≫ b ∈ RelativeRoot.cyclicTail α.val 1) :
      BH.apartment.depthFiltration y b (f (q ≫ b)) ≤
        BH.concaveRootSpan y (fun b => f (q ≫ b)) {b | q ≫ b ∈ RelativeRoot.cyclicTail α.val 1} :=
    le_iSup (fun b : {b : relativeRoots BH.i // q ≫ b.val ∈ RelativeRoot.cyclicTail α.val 1} =>
      BH.apartment.depthFiltration y b.val.val (f (q ≫ b.val.val))) ⟨⟨b, hb⟩, hres⟩
  apply le_antisymm
  · refine iSup_le fun b => ?_
    obtain ⟨m, _, -, hm⟩ := b.property
    rcases restrictionMultiple_eq_one_or_two BG BH q hroots α b.val.property hm.symm with rfl | rfl
    · apply le_sup_of_le_left
      refine le_iSup_of_le b.val.val (le_iSup_of_le b.val.property (le_iSup_of_le 1
        (le_iSup_of_le one_pos (le_iSup_of_le hm.symm ?_))))
      change BH.apartment.depthFiltration y b.val.val (f (q ≫ b.val.val)) ≤
        BH.apartment.depthFiltration y b.val.val (1 • f α.val)
      rw [← hm, one_nsmul, one_nsmul]
    · apply le_sup_of_le_right
      have hm' : q ≫ b.val.val = 1 • (2 • α.val) := by simpa only [one_nsmul] using hm.symm
      refine le_iSup_of_le b.val.val (le_iSup_of_le b.val.property (le_iSup_of_le 1
        (le_iSup_of_le one_pos (le_iSup_of_le hm' ?_))))
      change BH.apartment.depthFiltration y b.val.val (f (q ≫ b.val.val)) ≤
        BH.apartment.depthFiltration y b.val.val (1 • f (2 • α.val))
      rw [← hm, one_nsmul]
  · apply sup_le
    · refine iSup_le fun b => iSup_le fun hb => iSup_le fun m =>
        iSup_le fun hm => iSup_le fun hres => ?_
      refine (BH.apartment.depthFiltration_antitone y b ?_).trans
        (hgen b hb ⟨m, by omega, hm, hres.symm⟩)
      rcases restrictionMultiple_eq_one_or_two BG BH q hroots α hb hres with rfl | rfl
      · rw [hres, one_nsmul, one_nsmul]
      · rw [hres, two_nsmul, two_nsmul]
        exact hf _ (Or.inl α.property) _ (Or.inl α.property)
          (Or.inl (by rw [← two_nsmul, ← hres]; exact hroots b hb))
    · refine iSup_le fun b => iSup_le fun hb => iSup_le fun m =>
        iSup_le fun hm => iSup_le fun hres => ?_
      have hm' := restrictionDoubleMultiple_eq_one BG BH q hroots α hb hres
      subst m
      have hres' : q ≫ b = 2 • α.val := hres.trans (one_nsmul _)
      rw [one_nsmul, ← hres']
      exact hgen b hb ⟨2, by omega, two_pos, hres'.symm⟩

variable {Θ : Type u} [Group Θ] [Finite Θ] [IsCyclic Θ]
  (θ : Θ →* Aut H) (c : G ⟶ H) (hc : IsFixedPointRepresentation θ c)
  (ρ : Θ →* Equiv.Perm BH.ReducedBuilding) (hρ : IsThetaBuildingAction F θ BH ρ)
  (emb : BG.ReducedBuilding → BH.ReducedBuilding) (hemb : IsFixedPointEmbedding BG BH c ρ emb)
  (h : rationalPoints H) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)
  (htor : CommGroupScheme.groupHom q ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c)
  (ha : ∀ y : BG.Apartment, emb (BG.apartmentMap y) = h • BH.apartmentMap (a y))

set_option maxHeartbeats 2600000 in
include hroots hc hρ hemb htor ha in
/-- Fixed points of the two weighted terms give precisely the two lower
root-depth subgroups, with the original independent depth of the double. -/
theorem torusRestrictedDepthFiltration_sup_double_comap
    (hn : ¬ ringChar 𝓀[F] ∣ Nat.card Θ) (x : BG.Apartment)
    (hα2 : (2 : ℕ) • α.val ∈ relativeRoots BG.i) (d e : DepthIndex) (hle : e ≤ 2 • d) :
    (BH.apartment.torusRestrictedDepthFiltration (a x) q α.val d ⊔
        BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) e).comap
      (rationalPoints.map (c ≫ (H.innerIso h).inv)) =
        BG.apartment.depthFiltration x α.val d ⊔ BG.apartment.depthFiltration x (2 • α.val) e := by
  let j := c ≫ (H.innerIso h).inv
  let M := rationalPoints.map j
  let A := BH.apartment.torusRestrictedDepthFiltration (a x) q α.val d
  let B := BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) e
  let β : relativeRoots BG.i := ⟨2 • α.val, hα2⟩
  have hcmp := depthFiltration_eq_comap_torusRestricted BG BH c h q a htor emb
    hemb.injective hemb.equivariant ha hroots (isClosedSubgroup_of_cyclic_fixed hc) x
  change (A ⊔ B).comap M = BG.apartment.depthFiltration x α d ⊔ BG.apartment.depthFiltration x β e
  rw [hcmp α d, hcmp β e]
  change (A ⊔ B).comap M = A.comap M ⊔ B.comap M
  refine le_antisymm ?_ (sup_le (Subgroup.comap_mono le_sup_left) (Subgroup.comap_mono le_sup_right))
  let σ : Θ →* MulAut (rationalPoints H) := (rationalPoints.aut H).comp (conjugatedFixedPointAction θ h)
  have hstable (b : relativeRoots BG.i) (s : DepthIndex) (t : Θ) {g : rationalPoints H}
      (hg : g ∈ BH.apartment.torusRestrictedDepthFiltration (a x) q b.val s) :
      σ t g ∈ BH.apartment.torusRestrictedDepthFiltration (a x) q b.val s :=
    fixedPointWeightedRootStability F H G Θ θ c hc BG BH ρ hρ emb hemb h q a htor ha hroots x b s t g hg
  let : Smooth H.X.hom := BH.isConnectedReductive.smooth
  have hS := BG.isMaximalSplitTorus.isSplitSubtorus.1
  have hT := BH.isMaximalSplitTorus.isSplitSubtorus.1
  let qH := CommGroupScheme.groupHom q ≫ BH.i
  have hhigher : RelativeRoot.HasNoHigherRoots qH (2 • α.val) := by
    intro m hm
    rw [← mul_nsmul]
    exact three_le_not_mem_restrictedRoots BG BH q hroots α (2 * m) (by omega)
  have hnormalizer : A ≤ Subgroup.normalizer (B : Set (rationalPoints H)) := by
    refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro g hg
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    exact (RelativeRoot.double_subgroup_commute_of_noHigherRoots RelativeRoot.semigroupRealization
      RelativeRoot.semigroupCommutator RelativeRoot.cyclicRootFunctorComparison BH.isConnectedReductive.smooth
      hS qH α.property.1 (three_le_not_mem_restrictedRoots BG BH q hroots α)
      (Over.mk (𝟙 _)) w g
      (BH.apartment.torusRestrictedDepthFiltration_le_rootGroupPoints (a x) q _ hS hT hα2.1 e hw)
      (BH.apartment.torusRestrictedDepthFiltration_le_rootGroupPoints (a x) q _ hS hT α.property.1 d hg)).eq
  have hD : A ⊓ B = BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) (2 • d) :=
    torusRestrictedDepthFiltration_inf_double F G H BG BH c h q a emb htor
      hemb.equivariant ha hroots x α hα2.1 d e hle
  have hpow := restrictedRootDepthPrimeToP F H BH BG.S q hS (2 • α.val)
    hα2.1 hhigher (a x) (2 • d) (Nat.card Θ) hn
  change (∀ g h : ↥(BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) (2 • d)),
       g * h = h * g) ∧ Function.Bijective
       (fun g : ↥(BH.apartment.torusRestrictedDepthFiltration (a x) q (2 • α.val) (2 • d)) =>
       g ^ Nat.card Θ) at hpow
  rw [← hD] at hpow
  have hj := hc.conjugated h
  intro g hg
  change M g ∈ (↑(A ⊔ B) : Set (rationalPoints H)) at hg
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A B hnormalizer] at hg
  obtain ⟨v, hv, w, hw, hprod⟩ := Set.mem_mul.mp hg
  have hfixed (t : Θ) : σ t (v * w) = v * w := by
    rw [hprod]
    exact (hj.2 _ _).mp ⟨g, rfl⟩ t
  obtain ⟨v', hv', w', hw', hvfix, hwfix, hfac⟩ := Langlands.GroupTheory.fixedProductLifting
    Θ (rationalPoints H) σ A B (fun t {_} hg => hstable α d t hg)
    (fun t {_} hg => hstable β e t hg) hpow.1 hpow.2 v hv w hw hfixed
  obtain ⟨g₁, hg₁⟩ := (hj.2 _ v').mpr hvfix
  obtain ⟨g₂, hg₂⟩ := (hj.2 _ w').mpr hwfix
  change M g₁ = v' at hg₁
  change M g₂ = w' at hg₂
  have hgg : g₁ * g₂ = g := by
    let : Mono j.hom.hom := hj.1
    apply (cancel_mono j.hom.hom).mp
    change M (g₁ * g₂) = M g
    rw [map_mul, hg₁, hg₂, hfac, hprod]
  have hg₁' : g₁ ∈ A.comap M := by rw [Subgroup.mem_comap, hg₁]; exact hv'
  have hg₂' : g₂ ∈ B.comap M := by rw [Subgroup.mem_comap, hg₂]; exact hw'
  rw [← hgg]
  exact Subgroup.mul_mem _ ((le_sup_left : A.comap M ≤ _) hg₁')
    ((le_sup_right : B.comap M ≤ _) hg₂')

include hroots in
private theorem torusRestrictedDepthFiltration_double_eq_bot_of_not_mem
    (y : BH.Apartment) (hα2 : (2 : ℕ) • α.val ∉ relativeRoots BG.i) (d : DepthIndex) :
    BH.apartment.torusRestrictedDepthFiltration y q (2 • α.val) d = ⊥ := by
  refine le_bot_iff.mp (iSup_le fun b => iSup_le fun hb => iSup_le fun m =>
    iSup_le fun hm => iSup_le fun hres => ?_)
  obtain rfl := restrictionDoubleMultiple_eq_one BG BH q hroots α hb hres
  rw [one_nsmul] at hres
  exact False.elim (hα2 (hres ▸ hroots b hb))

end Langlands.Geometry.Building.MaximalUnramified

namespace Langlands.Geometry.Building.MaximalUnramified

/-- Every fixed point of a single upper restriction-ray span comes from the
lower concave Moy–Prasad group. -/
def FixedPointRestrictionRayStatement : Prop :=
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
    ∀ α : relativeRoots BG.i,
      (BH.concaveRootSpan (a x) (fun b => f (q ≫ b))
        {b | q ≫ b ∈ RelativeRoot.cyclicTail α.val 1}).comap
          (rationalPoints.map (c ≫ (H.innerIso h).inv)) ≤ BG.depthMoyPrasad hZG x f

set_option maxHeartbeats 1700000 in
theorem fixedPointRestrictionRay : FixedPointRestrictionRayStatement.{u} := by
  intro F _ _ _ _ H G _ _ Θ _ _ _ hn θ c hc BG hZG BH ρ hρ emb hemb h q a htor ha hroots x f hf α
  classical
  have hle (b : relativeRoots BG.i) :
      BG.apartment.depthFiltration x b (f b) ≤ BG.depthMoyPrasad hZG x f := by
    unfold BuildingData.depthMoyPrasad
    exact le_sup_of_le_right (le_iSup (fun b : relativeRoots BG.i =>
      BG.apartment.depthFiltration x b (f b)) b)
  rw [concaveRootSpan_restrictionRay_eq_sup BG BH q hroots α (a x) f hf]
  by_cases hdouble : (2 : ℕ) • α.val ∈ relativeRoots BG.i
  · have hdepth : f (2 • α.val) ≤ 2 • f α := by
      rw [two_nsmul, two_nsmul]
      exact hf _ (Or.inl α.property) _ (Or.inl α.property)
        (Or.inl (by rwa [← two_nsmul]))
    rw [torusRestrictedDepthFiltration_sup_double_comap BG BH q hroots α θ c hc ρ hρ emb hemb
      h a htor ha hn x hdouble _ _ hdepth]
    exact sup_le (hle α) (hle ⟨_, hdouble⟩)
  · rw [torusRestrictedDepthFiltration_double_eq_bot_of_not_mem BG BH q hroots α (a x) hdouble,
      sup_bot_eq, ← depthFiltration_eq_comap_torusRestricted BG BH c h q a htor emb
        hemb.injective hemb.equivariant ha hroots (isClosedSubgroup_of_cyclic_fixed hc) x α]
    exact hle α

end Langlands.Geometry.Building.MaximalUnramified
