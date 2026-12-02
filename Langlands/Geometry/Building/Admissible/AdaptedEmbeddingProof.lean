import Langlands.Geometry.Building.Admissible.AdaptedEmbeddingStatement
import Langlands.Geometry.Building.Admissible.ApartmentEmbedding.ChartTranslation
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.Geometry.Building.UnramifiedZeroTransport
import Langlands.Geometry.Building.ValuationBuildingQuotientComparison
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Torus.WeightRestriction

/-! # The admissible embedding through an adapted pair -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj Pointwise TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Plancherel

namespace Langlands.Geometry.Building

open ValuationBuildingData

private theorem chartTorusMap_mul
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {B : ValuationBuildingData G} {C : ValuationBuildingData H} {f : G ⟶ H}
    {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ C.S}
    (hc : IsChartTorusMap B C f g h φ) (k : rationalPoints G) :
    IsChartTorusMap B C f (k * g) (rationalPoints.map f k * h) φ := by
  unfold IsChartTorusMap at hc ⊢
  rw [innerIso_mul_hom, innerIso_mul_hom, Category.assoc, innerIso_hom_comp f k,
    reassoc_of% hc]
  rfl

section Buildings

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : ValuationBuildingData G} {C : ValuationBuildingData H}

/-- The translation space of the enlarged apartment is the full real cocharacter space.
The reduced quotient and the central character dual account for complementary directions. -/
theorem ValuationBuildingData.enlargedTranslation_bijective (B : ValuationBuildingData G)
    {T : B.ApartmentSplitting} (hT : B.SatisfiesAffineApartmentAxiom T) :
    Function.Bijective B.enlargedTranslation := by
  let j := CommGroupScheme.groupHom T.a ≫ B.i
  obtain ⟨hinj, hindex⟩ := characterRestriction F G B.isConnectedReductive T.centralTorus j
    hT.isSplitComponent
  let _ : (characterRestrict j).range.FiniteIndex := hindex
  let L : V T.centralTorus ≃ₗ[ℝ] (rationalCharacters G →+ ℝ) :=
    BruhatTits.Cartan.restrictionEvaluationEquiv hT.isSplitComponent.1.1.1 j hinj
  have hcentr (w : V T.centralTorus) :
      CentralFactor.dualEquiv G (B.enlargedTranslation (cocharacterMapReal T.a w)).2 = L w := by
    apply AddMonoidHom.ext
    intro χ
    rw [enlargedTranslation_snd, eval_cocharacterMapReal]
    change eval T.centralTorus (T.a ≫ BruhatTits.Cartan.characterRestriction B.i χ) w =
      eval T.centralTorus (BruhatTits.Cartan.characterRestriction j χ) w
    congr 2
  have hred (w : V T.centralTorus) :
      (B.enlargedTranslation (cocharacterMapReal T.a w)).1 = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rw [← hT.range_cocharacterMapReal_a]
    exact ⟨w, rfl⟩
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv₁ := congrArg Prod.fst hv
    have hv₂ : (B.enlargedTranslation v).2 = 0 := congrArg Prod.snd hv
    have hmem : v ∈ rootAnnihilator B.i := (Submodule.Quotient.mk_eq_zero _).mp hv₁
    rw [← hT.range_cocharacterMapReal_a] at hmem
    obtain ⟨w, rfl⟩ := hmem
    have hw : L w = 0 := by rw [← hcentr, hv₂, map_zero]
    rw [L.injective (hw.trans (map_zero L).symm), map_zero]
  · rintro ⟨d, c⟩
    obtain ⟨v, hv⟩ := (rootAnnihilator B.i).mkQ_surjective d
    obtain ⟨w, hw⟩ := L.surjective (CentralFactor.dualEquiv G (c - (B.enlargedTranslation v).2))
    refine ⟨v + cocharacterMapReal T.a w, ?_⟩
    rw [map_add]
    apply Prod.ext
    · change (rootAnnihilator B.i).mkQ v + (B.enlargedTranslation (cocharacterMapReal T.a w)).1 = d
      rw [hred, add_zero, hv]
    · have h := (CentralFactor.dualEquiv G).injective ((hcentr w).trans hw)
      change (B.enlargedTranslation v).2 + (B.enlargedTranslation (cocharacterMapReal T.a w)).2 = c
      rw [h, add_sub_cancel]

private theorem enlargedChart_cover (g : rationalPoints G) (z : B.EnlargedBuilding) :
    ∃ (k : rationalPoints G) (a : B.EnlargedApartment),
      k • B.enlargedTranslatedApartmentMap g a = z := by
  obtain ⟨k, a, ha⟩ := B.exists_smul_apartmentMap z.1
  refine ⟨k * g⁻¹, (a, k⁻¹ • z.2), ?_⟩
  rw [enlargedTranslatedApartmentMap, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
  exact Prod.ext ha (smul_inv_smul k z.2)

/-- The reduced quotient relation also identifies the enlarged coordinates since the
sharp fixer acts trivially on the central factor. -/
private theorem enlarged_eq_has_normalizer (hB : B.apartment.IsTopologyCompatible)
    {k : rationalPoints G} {a b : B.EnlargedApartment}
    (he : k • B.enlargedApartmentMap a = B.enlargedApartmentMap b) :
    ∃ n : normalizerPoints B.i, n • a = b := by
  have he₁ : k • B.apartmentMap a.1 = B.apartmentMap b.1 := congrArg Prod.fst he
  have he' : ApartmentQuotient.mk B.apartment.sharpFixerFamily (k, a.1) =
      ApartmentQuotient.mk B.apartment.sharpFixerFamily (1, b.1) := by
    rw [ApartmentQuotient.mk_eq_smul_apartment B.apartment.sharpFixerFamily k]
    exact he₁
  obtain ⟨n, hn, hp⟩ := (ApartmentQuotient.mk_eq_mk_iff _ _ _ _ _).mp he'
  change k⁻¹ * 1 * (n : rationalPoints G) ∈ B.sharpFixer {a.1} at hp
  rw [mul_one] at hp
  have hp' : k⁻¹ * (n : rationalPoints G) ∈ rationalCommonNormKernel G :=
    B.sharpFixer_le_rationalCommonNormKernel hB (Set.mem_singleton a.1) hp
  have hc := (CentralFactor.smul_eq_self_iff G _ a.2).mpr hp'
  have he₂ : k • a.2 = b.2 := congrArg Prod.snd he
  refine ⟨n, Prod.ext hn ?_⟩
  change (n : rationalPoints G) • a.2 = b.2
  rw [← he₂, ← mul_inv_cancel_left k (n : rationalPoints G), mul_smul, hc]

private theorem exists_admissible_of_adapted
    (hB : B.apartment.IsTopologyCompatible) (hV : Function.Bijective B.enlargedTranslation)
    {f : G ⟶ H} {A : CommGroupScheme (Spec (CommRingCat.of F))} {aG : A.toGrp ⟶ G}
    {x : B.EnlargedBuilding} {y : C.EnlargedBuilding} (had : IsAdaptedPair B C f aG x y) :
    ∃ θ : B.EnlargedBuilding → C.EnlargedBuilding, IsAdmissibleEnlargedMap B C f θ ∧ θ x = y := by
  classical
  obtain ⟨g, x₀, hx⟩ := enlargedChart_cover (B := B) 1 x
  have hx : B.enlargedTranslatedApartmentMap g x₀ = x := by
    simpa only [enlargedTranslatedApartmentMap, one_smul] using hx
  obtain ⟨h, φ, y₀, hy, hA⟩ := had.isAdaptedChart g x₀ hx
  let L : V B.S ≃ₗ[ℝ] (TranslationSpace B.i × CentralFactor G) :=
    LinearEquiv.ofBijective B.enlargedTranslation hV
  let a (z : B.EnlargedApartment) : C.EnlargedApartment :=
    C.enlargedTranslation (cocharacterMapReal φ (L.symm (z -ᵥ x₀))) +ᵥ y₀
  have ha (v : V B.S) :
      a (B.enlargedTranslation v +ᵥ x₀) =
        C.enlargedTranslation (cocharacterMapReal φ v) +ᵥ y₀ := by
    dsimp only [a]
    rw [vadd_vsub, show B.enlargedTranslation v = L v from rfl, L.symm_apply_apply]
  have ha' (v : V B.S) (z : B.EnlargedApartment) :
      a (B.enlargedTranslation v +ᵥ z) =
        C.enlargedTranslation (cocharacterMapReal φ v) +ᵥ a z := by
    dsimp only [a]
    rw [vadd_vsub_assoc, map_add, show B.enlargedTranslation v = L v from rfl,
      L.symm_apply_apply, map_add, map_add, vadd_vadd]
  have hcoord (z : B.EnlargedApartment) : ∃ v, B.enlargedTranslation v +ᵥ x₀ = z := by
    refine ⟨L.symm (z -ᵥ x₀), ?_⟩
    change L (L.symm (z -ᵥ x₀)) +ᵥ x₀ = z
    rw [L.apply_symm_apply, vsub_vadd]
  have hcompat (k k' : rationalPoints G) (z z' : B.EnlargedApartment)
      (he : k • B.enlargedTranslatedApartmentMap g z =
        k' • B.enlargedTranslatedApartmentMap g z') :
      rationalPoints.map f k • C.enlargedTranslatedApartmentMap h (a z) =
        rationalPoints.map f k' • C.enlargedTranslatedApartmentMap h (a z') := by
    let t := k'⁻¹ * k
    have ht : t • B.enlargedTranslatedApartmentMap g z = B.enlargedTranslatedApartmentMap g z' := by
      rw [show t = k'⁻¹ * k from rfl, mul_smul, he, inv_smul_smul]
    have hbase : (g⁻¹ * (t * g)) • B.enlargedApartmentMap z = B.enlargedApartmentMap z' := by
      rw [mul_smul, mul_smul]
      change g⁻¹ • (t • B.enlargedTranslatedApartmentMap g z) = B.enlargedApartmentMap z'
      rw [ht, enlargedTranslatedApartmentMap, inv_smul_smul]
    obtain ⟨n, hn⟩ := enlarged_eq_has_normalizer hB hbase
    let n' := g * (n : rationalPoints G) * g⁻¹
    have hn' : n' • B.enlargedTranslatedApartmentMap g z =
        B.enlargedTranslatedApartmentMap g z' := by
      simp only [n', enlargedTranslatedApartmentMap, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
      rw [mul_smul, B.normalizer_smul_enlargedApartmentMap, hn]
    have hfix : n'⁻¹ * t ∈ B.enlargedStabilizer (B.enlargedTranslatedApartmentMap g z) := by
      change (n'⁻¹ * t) • B.enlargedTranslatedApartmentMap g z =
        B.enlargedTranslatedApartmentMap g z
      rw [mul_smul, ht, ← hn', inv_smul_smul]
    obtain ⟨v, rfl⟩ := hcoord z
    obtain ⟨w, rfl⟩ := hcoord z'
    rw [ha, ha]
    change rationalPoints.map f k • C.enlargedChartTranslate h φ y₀ v =
      rationalPoints.map f k' • C.enlargedChartTranslate h φ y₀ w
    have hf_fix : rationalPoints.map f (n'⁻¹ * t) • C.enlargedChartTranslate h φ y₀ v =
        C.enlargedChartTranslate h φ y₀ v :=
      hA.stabilizer_le v hfix
    have hf_t : rationalPoints.map f t • C.enlargedChartTranslate h φ y₀ v =
        C.enlargedChartTranslate h φ y₀ w := by
      calc
        _ = rationalPoints.map f (n' * (n'⁻¹ * t)) • C.enlargedChartTranslate h φ y₀ v := by
          rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, mul_smul, hf_fix, hA.normalizer_equivariant n v w hn]
    calc
      _ = rationalPoints.map f (k' * t) • C.enlargedChartTranslate h φ y₀ v := by
        rw [show k' * t = k from mul_inv_cancel_left _ _]
      _ = _ := by rw [map_mul, mul_smul, hf_t]
  choose k z hz using fun b => enlargedChart_cover (B := B) g b
  let θ (b : B.EnlargedBuilding) :=
    rationalPoints.map f (k b) • C.enlargedTranslatedApartmentMap h (a (z b))
  have heval (k' : rationalPoints G) (z' : B.EnlargedApartment) :
      θ (k' • B.enlargedTranslatedApartmentMap g z') =
        rationalPoints.map f k' • C.enlargedTranslatedApartmentMap h (a z') :=
    hcompat _ _ _ _ (hz _)
  refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
  · intro l b
    obtain ⟨k', z', rfl⟩ := enlargedChart_cover (B := B) g b
    rw [← mul_smul, heval, heval, map_mul, mul_smul]
  · intro g'
    let k' := g' * g⁻¹
    have hk : k' * g = g' := inv_mul_cancel_right _ _
    have hc := chartTorusMap_mul hA.isChartTorusMap k'
    rw [hk] at hc
    refine ⟨_, φ, hc, a, ?_, ha'⟩
    intro z'
    have hchart : k' • B.enlargedTranslatedApartmentMap g z' =
        B.enlargedTranslatedApartmentMap g' z' := by
      simp only [enlargedTranslatedApartmentMap, ← mul_smul, hk]
    rw [← hchart, heval]
    simp only [enlargedTranslatedApartmentMap, mul_smul]
  · have he := heval 1 x₀
    rw [one_smul, hx, map_one, one_smul, show a x₀ = y₀ by simp [a], hy] at he
    exact he

private theorem cocharacter_smul_enlargedApartmentMap (ν : cocharacterLattice B.S)
    (z : B.EnlargedApartment) :
    rationalPoints.map B.i
        (CocharacterUniformizer.latticeSection F B.S (Multiplicative.ofAdd ν)) •
      B.enlargedApartmentMap z =
    B.enlargedApartmentMap (B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν) +ᵥ z) := by
  let s := CocharacterUniformizer.latticeSection F B.S (Multiplicative.ofAdd ν)
  have hu : localFieldOrder F (SplitTorusValuation.uniformizerUnit F) = 1 := by
    simp [localFieldOrder, SplitTorusValuation.fieldOrderUnits_uniformizerUnit]
  have ht := (IntegerValuationBuildingData.ofLocal B).translation_cocharacterCentralizerPoint
    ν (SplitTorusValuation.uniformizerUnit F)
  rw [IntegerValuationBuildingData.ofLocal_translation, IntegerValuation.order_normalized, hu] at ht
  change (B.translation (rationalPoints.map B.centralizer.s s)).toAdd = (-1 : ℝ) ⊗ₜ[ℤ] ν at ht
  apply Prod.ext
  · change rationalPoints.map B.i s • B.apartmentMap z.1 =
      B.apartmentMap ((B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν)).1 +ᵥ z.1)
    have hp : rationalPoints.map B.i s =
        rationalPoints.map B.centralizer.j (rationalPoints.map B.centralizer.s s) := by
      rw [← rationalPoints.map_comp_apply, B.centralizer.comp_eq]
    rw [hp, B.centralizer_smul_apartmentMap, ht, B.enlargedTranslation_fst]
  · change rationalPoints.map B.i s • z.2 = (B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν)).2 + z.2
    apply (CentralFactor.dualEquiv G).injective
    apply AddMonoidHom.ext
    intro χ
    have hc : (rationalCharacters.equivCharacterLattice B.S).symm
        (BruhatTits.Cartan.characterRestriction B.i χ) = characterRestrict B.i χ := by
      simp [BruhatTits.Cartan.characterRestriction]
    rw [CentralFactor.smul_apply, ← rationalCharacterValuation_characterRestrict B.i,
      ← hc, CocharacterUniformizer.rationalCharacterValuation_latticeSection, map_add,
      AddMonoidHom.add_apply, B.enlargedTranslation_snd, eval_tmul]
    ring

private theorem enlargedChartTranslate_neg_tmul {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (h : rationalPoints H) (φ : T ⟶ C.S) (y₀ : C.EnlargedApartment) (ν : cocharacterLattice T) :
    C.enlargedChartTranslate h φ y₀ ((-1 : ℝ) ⊗ₜ[ℤ] ν) =
    rationalPoints.map (CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom)
        (CocharacterUniformizer.latticeSection F T (Multiplicative.ofAdd ν)) •
      C.enlargedTranslatedApartmentMap h y₀ := by
  rw [enlargedChartTranslate, cocharacterMapReal_tmul]
  simp only [enlargedTranslatedApartmentMap]
  rw [← cocharacter_smul_enlargedApartmentMap]
  simp only [rationalPoints.map_comp_apply, map_latticeSection,
    rationalPoints.map_apply (H.innerIso h).hom, comp_innerIso_hom, constantPoint_self,
    mul_smul, inv_smul_smul]

private theorem enlargedTranslatedApartmentMap_lineMap_of_two_eq
    {h h' : rationalPoints H} {a b a' b' : C.EnlargedApartment}
    (ha : C.enlargedTranslatedApartmentMap h a = C.enlargedTranslatedApartmentMap h' a')
    (hb : C.enlargedTranslatedApartmentMap h b = C.enlargedTranslatedApartmentMap h' b')
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    C.enlargedTranslatedApartmentMap h (AffineMap.lineMap a b t) =
    C.enlargedTranslatedApartmentMap h' (AffineMap.lineMap a' b' t) := by
  apply Prod.ext
  · have h₁ : h • C.apartmentMap a.1 = h' • C.apartmentMap a'.1 := congrArg Prod.fst ha
    have h₂ : h • C.apartmentMap b.1 = h' • C.apartmentMap b'.1 := congrArg Prod.fst hb
    have h₁' : (h'⁻¹ * h) • C.apartmentMap a.1 = C.apartmentMap a'.1 := by
      rw [mul_smul, h₁, inv_smul_smul]
    have h₂' : (h'⁻¹ * h) • C.apartmentMap b.1 = C.apartmentMap b'.1 := by
      rw [mul_smul, h₂, inv_smul_smul]
    have hseg := C.apartment.smul_apartmentMap_lineMap_of_two_eq C.isConnectedReductive
      C.isMaximalSplitTorus (h'⁻¹ * h) a.1 b.1 a'.1 b'.1 h₁' h₂' ht₀ ht₁
    change (h'⁻¹ * h) • C.apartmentMap (AffineMap.lineMap a.1 b.1 t) =
      C.apartmentMap (AffineMap.lineMap a'.1 b'.1 t) at hseg
    change h • C.apartmentMap (AffineMap.lineMap a b t).1 =
      h' • C.apartmentMap (AffineMap.lineMap a' b' t).1
    rw [AffineMap.fst_lineMap, AffineMap.fst_lineMap, ← hseg, mul_smul, smul_inv_smul]
  · have hline (k : rationalPoints H) (c d : CentralFactor H) :
        k • AffineMap.lineMap c d t = AffineMap.lineMap (k • c) (k • d) t := by
      let δ := (CentralFactor.translation H k).toAdd
      have hδ (c : CentralFactor H) : k • c = c + δ := rfl
      simp only [hδ, add_comm _ δ]
      exact AffineMap.vadd_lineMap δ c d t
    change h • (AffineMap.lineMap a b t).2 = h' • (AffineMap.lineMap a' b' t).2
    rw [AffineMap.snd_lineMap, AffineMap.snd_lineMap, hline, hline,
      show h • a.2 = h' • a'.2 from congrArg Prod.snd ha,
      show h • b.2 = h' • b'.2 from congrArg Prod.snd hb]

private theorem mem_of_convex_of_lattice {M : Type u} [AddCommGroup M]
    {s : Set (ℝ ⊗[ℤ] M)} (hs : Convex ℝ s)
    (hM : ∀ ν : M, (1 : ℝ) ⊗ₜ[ℤ] ν ∈ s) (v : ℝ ⊗[ℤ] M) : v ∈ s := by
  have hline (ν : M) (r : ℝ) : r ⊗ₜ[ℤ] ν ∈ s := by
    have hi (n : ℤ) : (n : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] ν) ∈ s := by
      simpa only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
        smul_eq_mul, mul_one]
        using hM (n • ν)
    let n : ℤ := ⌊r⌋
    have hn : (n : ℝ) ≤ r := Int.floor_le r
    have hn' : r < (n : ℝ) + 1 := Int.lt_floor_add_one r
    have h := hs (hi n) (hi (n + 1))
      (a := 1 - (r - (n : ℝ))) (b := r - (n : ℝ))
      (by linarith) (by linarith) (by ring)
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul']
    convert h using 1
    rw [Int.cast_add, Int.cast_one]
    module
  have hall (z : ℝ ⊗[ℤ] M) : ∀ r : ℝ, r • z ∈ s := by
    induction z using TensorProduct.inductionOn with
    | tmul a ν =>
      intro r
      simpa only [TensorProduct.smul_tmul', smul_eq_mul] using hline ν (r * a)
    | add z z' hz hz' =>
      intro r
      have h := hs (hz (2 * r)) (hz' (2 * r))
        (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
        (by norm_num) (by norm_num) (by norm_num)
      convert h using 1
      module
  simpa only [one_smul] using hall v 1

/-- Enlarged chart translations by a common split torus agree on the overlap
of the charts, as in KP Proposition 9.7.2(1). -/
private theorem enlargedChartTranslate_eq {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {h h' : rationalPoints H} {φ φ' : T ⟶ C.S} {y₀ y₀' : C.EnlargedApartment}
    (hφ : CommGroupScheme.groupHom φ ≫ C.i ≫ (H.innerIso h).hom =
      CommGroupScheme.groupHom φ' ≫ C.i ≫ (H.innerIso h').hom)
    (hy : C.enlargedTranslatedApartmentMap h y₀ = C.enlargedTranslatedApartmentMap h' y₀')
    (v : V T) :
    C.enlargedChartTranslate h φ y₀ v = C.enlargedChartTranslate h' φ' y₀' v := by
  let s : Set (V T) :=
    {w | C.enlargedChartTranslate h φ y₀ w = C.enlargedChartTranslate h' φ' y₀' w}
  have hs : Convex ℝ s := by
    intro w hw z hz a b ha hb hab
    have he : a • w + b • z = AffineMap.lineMap w z b := by
      rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    have hshift (q : T ⟶ C.S) (c : C.EnlargedApartment) :
        C.enlargedTranslation (cocharacterMapReal q (AffineMap.lineMap w z b)) +ᵥ c =
          AffineMap.lineMap (C.enlargedTranslation (cocharacterMapReal q w) +ᵥ c)
            (C.enlargedTranslation (cocharacterMapReal q z) +ᵥ c) b :=
      ((AffineEquiv.vaddConst ℝ c).toAffineMap.comp
        (C.enlargedTranslation.comp (cocharacterMapReal q)).toAffineMap).apply_lineMap _ _ _
    change C.enlargedChartTranslate h φ y₀ (a • w + b • z) =
      C.enlargedChartTranslate h' φ' y₀' (a • w + b • z)
    rw [he, enlargedChartTranslate, enlargedChartTranslate, hshift, hshift]
    exact enlargedTranslatedApartmentMap_lineMap_of_two_eq hw hz hb (by linarith)
  have hM (ν : cocharacterLattice T) : (1 : ℝ) ⊗ₜ[ℤ] ν ∈ s := by
    have he : (1 : ℝ) ⊗ₜ[ℤ] ν = (-1 : ℝ) ⊗ₜ[ℤ] (-ν) := by
      simp only [TensorProduct.tmul_neg, TensorProduct.neg_tmul, neg_neg]
    change C.enlargedChartTranslate h φ y₀ _ = C.enlargedChartTranslate h' φ' y₀' _
    rw [he, enlargedChartTranslate_neg_tmul, enlargedChartTranslate_neg_tmul, hφ, hy]
  exact mem_of_convex_of_lattice hs hM v

private theorem admissible_chart_translate {f : G ⟶ H}
    {θ : B.EnlargedBuilding → C.EnlargedBuilding} (hθ : IsAdmissibleEnlargedMap B C f θ)
    {x : B.EnlargedBuilding} {y : C.EnlargedBuilding} (hxy : θ x = y)
    {g : rationalPoints G} {x₀ : B.EnlargedApartment} {h : rationalPoints H} {φ : B.S ⟶ C.S}
    {y₀ : C.EnlargedApartment} (hx : B.enlargedTranslatedApartmentMap g x₀ = x)
    (hφ : IsChartTorusMap B C f g h φ) (hy : C.enlargedTranslatedApartmentMap h y₀ = y)
    (v : V B.S) :
    θ (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation v +ᵥ x₀)) =
      C.enlargedChartTranslate h φ y₀ v := by
  obtain ⟨h', φ', hφ', a, ha, ha'⟩ := hθ.apartment g
  have hbase : C.enlargedTranslatedApartmentMap h' (a x₀) = y := by
    rw [← ha, hx, hxy]
  unfold IsChartTorusMap at hφ hφ'
  rw [ha, ha']
  exact enlargedChartTranslate_eq (hφ'.symm.trans hφ) (hbase.trans hy.symm) v

private theorem admissible_eq_of_eq_at (hV : Function.Surjective B.enlargedTranslation)
    {f : G ⟶ H} {θ θ' : B.EnlargedBuilding → C.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B C f θ) (hθ' : IsAdmissibleEnlargedMap B C f θ')
    {x : B.EnlargedBuilding} (hxy : θ x = θ' x) : θ = θ' := by
  obtain ⟨g, x₀, hg⟩ := enlargedChart_cover (B := B) 1 x
  have hx : B.enlargedTranslatedApartmentMap g x₀ = x := by
    simpa only [enlargedTranslatedApartmentMap, one_smul] using hg
  obtain ⟨h, φ, hφ, a, ha, -⟩ := hθ.apartment g
  have hy : C.enlargedTranslatedApartmentMap h (a x₀) = θ x := by rw [← ha, hx]
  funext z
  obtain ⟨k, z₀, rfl⟩ := enlargedChart_cover (B := B) g z
  obtain ⟨v, hv⟩ := hV (z₀ -ᵥ x₀)
  have he : B.enlargedTranslation v +ᵥ x₀ = z₀ := by rw [hv, vsub_vadd]
  rw [← he, hθ.map_smul, hθ'.map_smul,
    admissible_chart_translate hθ rfl hx hφ hy, admissible_chart_translate hθ' hxy.symm hx hφ hy]

private theorem cocharacter_injective_of_chartTorusMap {f : G ⟶ H} [Mono f.hom.hom]
    {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ C.S}
    (hc : IsChartTorusMap B C f g h φ) : Function.Injective (cocharacterMapReal φ) := by
  have : Mono B.i.hom.hom := Over.mono_of_mono_left _
  have : IsIso (G.innerIso g).hom.hom.hom :=
    (Grp.forget (Over (Spec (CommRingCat.of F)))).map_isIso (G.innerIso g).hom
  unfold IsChartTorusMap at hc
  have : Mono ((CommGroupScheme.groupHom φ).hom.hom ≫ (C.i ≫ (H.innerIso h).hom).hom.hom) := by
    rw [← Grp.comp_hom_hom, ← hc]
    simp only [Grp.comp_hom_hom]
    infer_instance
  have : Mono (CommGroupScheme.groupHom φ).hom.hom :=
    mono_of_mono (CommGroupScheme.groupHom φ).hom.hom (C.i ≫ (H.innerIso h).hom).hom.hom
  exact cocharacterMapReal_injective φ

private theorem admissibleEnlarged_injective (hcommon : B.HasCommonApartments)
    (hB : Function.Surjective B.enlargedTranslation) (hC : Function.Injective C.enlargedTranslation)
    {f : G ⟶ H} [Mono f.hom.hom] {θ : B.EnlargedBuilding → C.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B C f θ) : Function.Injective θ := by
  rintro ⟨x, c⟩ ⟨y, d⟩ hxy
  obtain ⟨g, a, b, ha, hb⟩ := hcommon x y
  let p : B.EnlargedApartment := (a, g⁻¹ • c)
  let q : B.EnlargedApartment := (b, g⁻¹ • d)
  have hp : B.enlargedTranslatedApartmentMap g p = (x, c) := Prod.ext ha (smul_inv_smul _ _)
  have hq : B.enlargedTranslatedApartmentMap g q = (y, d) := Prod.ext hb (smul_inv_smul _ _)
  obtain ⟨h, φ, hφ, aMap, hchart, haff⟩ := hθ.apartment g
  rw [← hp, ← hq, hchart, hchart] at hxy
  unfold enlargedTranslatedApartmentMap at hxy
  have hcoord : aMap p = aMap q :=
    C.enlargedApartmentMap_injective
      (C.apartment.apartmentMap_injective C.isConnectedReductive C.isMaximalSplitTorus)
      (smul_left_cancel h hxy)
  obtain ⟨v, hv⟩ := hB (q -ᵥ p)
  have ht : B.enlargedTranslation v +ᵥ p = q := by rw [hv, vsub_vadd]
  have hf := haff v p
  rw [ht, ← hcoord] at hf
  have hzero : C.enlargedTranslation (cocharacterMapReal φ v) = 0 :=
    vadd_right_cancel (aMap p) (by simpa only [zero_vadd] using hf.symm)
  have hvzero : v = 0 := by
    apply cocharacter_injective_of_chartTorusMap hφ
    apply hC
    simpa only [map_zero] using hzero
  rw [hvzero, map_zero, zero_vadd] at ht
  rw [← hp, ← hq, ht]

/-- Every relative root of the source is the restriction of a target root.
Thus cocharacter translation in the target detects reduced source directions. -/
private theorem reducedTranslation_eq_zero_of_chartTorusMap {f : G ⟶ H} [Mono f.hom.hom]
    {h : rationalPoints H} {φ : B.S ⟶ C.S} (hc : IsChartTorusMap B C f 1 h φ)
    {v : V B.S} (hv : (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace C.i) = 0) :
    (Submodule.Quotient.mk v : TranslationSpace B.i) = 0 := by
  let j := f ≫ (H.innerIso h).inv
  have hj : B.i ≫ j = CommGroupScheme.groupHom φ ≫ C.i := by
    unfold IsChartTorusMap at hc
    rw [innerIso_one_hom, Category.id_comp] at hc
    have he := congrArg (fun q : B.S.toGrp ⟶ H => q ≫ (H.innerIso h).inv) hc
    simpa only [j, Category.assoc, Iso.hom_inv_id, Category.comp_id] using he
  have : IsIso (H.innerIso h).inv.hom.hom :=
    (Grp.forget (Over (Spec (CommRingCat.of F)))).map_isIso (H.innerIso h).inv
  have : Mono j.hom.hom := by
    dsimp only [j]
    rw [Grp.comp_hom_hom]
    infer_instance
  have : Smooth H.X.hom := C.isConnectedReductive.smooth
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply mem_rootAnnihilator.mpr
  intro χ hχ
  have hχ' := roots_subset_comp j B.i (show χ ∈ roots B.i from hχ)
  rw [hj] at hχ'
  obtain ⟨-, τ, hτ, hτχ⟩ := (mem_roots_comp_iff C.isMaximalSplitTorus.1.1
    B.isMaximalSplitTorus.1.1 φ C.i χ).mp hχ'
  have hz := mem_rootAnnihilator.mp ((Submodule.Quotient.mk_eq_zero _).mp hv) τ
    (show τ ∈ relativeRoots C.i from hτ)
  rwa [eval_cocharacterMapReal, hτχ] at hz

private theorem normalizerApartmentEmbedding_of_admissible {f : G ⟶ H} [Mono f.hom.hom]
    {ϕ : B.ReducedBuilding → C.ReducedBuilding} (hϕ : IsAdmissibleMap B C f ϕ)
    (g : rationalPoints G) :
    IsNormalizerApartmentEmbedding B C f
      (fun z => rationalPoints.map f g⁻¹ • ϕ (B.translatedApartmentMap g z)) := by
  have hnorm (z : B.Apartment) : rationalPoints.map f g⁻¹ • ϕ (B.translatedApartmentMap g z) =
      ϕ (B.apartmentMap z) := by
    rw [translatedApartmentMap, hϕ.map_smul, map_inv, inv_smul_smul]
  simp only [hnorm]
  obtain ⟨h, φ, hc, a, ha, haff⟩ := hϕ.apartment 1
  simp only [translatedApartmentMap_one] at ha
  refine ⟨⟨h, φ, hc, a, ha, haff⟩, ?_, ?_⟩
  · intro n z
    rw [← B.normalizer_smul_apartmentMap, hϕ.map_smul]
  · intro x y hxy
    change ϕ (B.apartmentMap x) = ϕ (B.apartmentMap y) at hxy
    rw [ha, ha, translatedApartmentMap, translatedApartmentMap] at hxy
    have hcoord : a x = a y :=
      C.apartment.apartmentMap_injective C.isConnectedReductive C.isMaximalSplitTorus
        (smul_left_cancel h hxy)
    obtain ⟨v, hv⟩ := (rootAnnihilator B.i).mkQ_surjective (y -ᵥ x)
    have ht : (Submodule.Quotient.mk v : TranslationSpace B.i) +ᵥ x = y := by
      change (rootAnnihilator B.i).mkQ v +ᵥ x = y
      rw [hv, vsub_vadd]
    have hf := haff v x
    rw [ht, ← hcoord] at hf
    have hzero : (Submodule.Quotient.mk (cocharacterMapReal φ v) : TranslationSpace C.i) = 0 :=
      vadd_right_cancel (a x) (by simpa only [zero_vadd] using hf.symm)
    rw [reducedTranslation_eq_zero_of_chartTorusMap hc hzero, zero_vadd] at ht
    exact ht

end Buildings

/-- KP Proposition 14.6.1 for the buildings of a valid building assignment. -/
theorem adaptedEmbedding : AdaptedEmbeddingStatement.{u} := by
  intro 𝔅 h𝔅 F _ _ _ _ G H M _ _ _ hG hH hM e he A aG _ m hm eM hem
  dsimp only
  intro x y had
  let BG := 𝔅.buildingData F G hG
  let BH := 𝔅.buildingData F H hH
  let BM := 𝔅.buildingData F M hM
  have hB : BG.apartment.IsTopologyCompatible :=
    (h𝔅 F G hG).affineRootSystem.apartmentAxioms.topologyCompatible
  have hV := BG.enlargedTranslation_bijective (h𝔅 F G hG).affineStructure
  obtain ⟨θ, hθ, hxy⟩ := exists_admissible_of_adapted hB hV had
  refine ⟨⟨θ, ⟨hθ, hxy⟩, ?_⟩, ?_⟩
  · intro θ' hθ'
    exact admissible_eq_of_eq_at hV.2 hθ'.1 hθ (hθ'.2.trans hxy.symm)
  · intro θ' hθ' hxy'
    refine ⟨?_, ?_⟩
    · intro g x₀ h φ y₀ hx hφ hy v
      exact admissible_chart_translate hθ' hxy' hx hφ hy v
    · intro ϕ ψ hϕ hψ hfac yM c hy g x₀ hx
      have : Mono m.hom.hom := hm.1
      have : Mono eM.hom.hom := by
        have : Mono (eM.hom.hom ≫ m.hom.hom) := by
          rw [← Grp.comp_hom_hom, hem]
          have : Mono e.hom.hom.left := he.mono
          exact Over.mono_of_mono_left _
        exact mono_of_mono eM.hom.hom m.hom.hom
      have hcommon : BM.HasCommonApartments :=
        (h𝔅 F M hM).existenceOfBuilding.building.hasCommonApartments BM
      have hψinj := admissibleEnlarged_injective hcommon
        (BM.enlargedTranslation_bijective (h𝔅 F M hM).affineStructure).2
        (BH.enlargedTranslation_bijective (h𝔅 F H hH).affineStructure).1 hψ
      have hpair := hψinj ((hfac x).symm.trans (hxy'.trans hy.symm))
      refine ⟨normalizerApartmentEmbedding_of_admissible hϕ g, ?_⟩
      rw [hx]
      exact congrArg Prod.fst hpair

end Langlands.Geometry.Building
