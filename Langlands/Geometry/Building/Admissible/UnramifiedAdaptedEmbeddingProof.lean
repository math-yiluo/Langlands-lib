import Langlands.Geometry.Building.Admissible.UnramifiedAdaptedEmbeddingStatement
import Langlands.Geometry.Building.ApartmentQuotientSegment
import Langlands.Geometry.Building.IntegerAffineRootFibreInfinitude
import Langlands.Geometry.Building.IntegerValuationChamberBounded
import Langlands.Geometry.Building.IntegerValuationCommonApartmentsProof
import Langlands.Geometry.Building.IntegerValuationOneStabilizerBounded
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.RelativeSplitCentralDirectionsProof
import Langlands.GroupScheme.Rational.SplitComponentProof

/-! # Admissible embeddings through enlarged adapted pairs over the maximal unramified field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.BruhatTits Langlands.Geometry.Building.IntegerValuation
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building
namespace IntegerValuationBuildingData

variable {k : Type u} [Field k] {v : Valuation k (WithZero (Multiplicative ℤ))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {B : IntegerValuationBuildingData v G} {C : IntegerValuationBuildingData v H}

/-- The reduced quotient and central character dual together recover all cocharacter directions. -/
private theorem enlargedTranslation_bijective (B : IntegerValuationBuildingData v G)
    {A : CommGroupScheme (Spec (CommRingCat.of k))} {aG : A.toGrp ⟶ G}
    (haG : IsSplitComponent aG) : Function.Bijective B.enlargedTranslation := by
  obtain ⟨-, -, -, -, -, -, hsplit⟩ :=
    relativeSplitCentralDirections k G B.isConnectedReductive B.S B.i B.isMaximalSplitTorus
  obtain ⟨j, hj, -, -, hrange, -, -⟩ := hsplit A aG haG
  have hrange' : (cocharacterMapReal j).range = rootAnnihilator B.i := hrange
  obtain ⟨hinj, hindex⟩ := characterRestriction k G B.isConnectedReductive A aG haG
  let _ : (characterRestrict aG).range.FiniteIndex := hindex
  let L := Cartan.restrictionEvaluationEquiv haG.isCentralSplitTorus.isSplitSubtorus.1 aG hinj
  have hcentral (w : V A) :
      EnlargedCentral.equiv v G (B.enlargedTranslation (cocharacterMapReal j w)).2 = L w := by
    apply AddMonoidHom.ext
    intro χ
    change eval B.S (Cartan.characterRestriction B.i χ) (cocharacterMapReal j w) =
      eval A (Cartan.characterRestriction aG χ) w
    rw [eval_cocharacterMapReal, ← hj]
    rfl
  have hred (w : V A) : (B.enlargedTranslation (cocharacterMapReal j w)).1 = 0 := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change cocharacterMapReal j w ∈ rootAnnihilator B.i
    rw [← hrange']
    exact ⟨w, rfl⟩
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hmem : w ∈ rootAnnihilator B.i :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hw)
    rw [← hrange'] at hmem
    obtain ⟨z, rfl⟩ := hmem
    have hz : L z = 0 := by
      rw [← hcentral, show (B.enlargedTranslation (cocharacterMapReal j z)).2 = 0 from
        congrArg Prod.snd hw, map_zero]
    rw [L.injective (hz.trans (map_zero L).symm), map_zero]
  · rintro ⟨d, c⟩
    obtain ⟨w, hw⟩ := (rootAnnihilator B.i).mkQ_surjective d
    obtain ⟨z, hz⟩ := L.surjective (EnlargedCentral.equiv v G (c - (B.enlargedTranslation w).2))
    refine ⟨w + cocharacterMapReal j z, ?_⟩
    rw [map_add]
    apply Prod.ext
    · change (rootAnnihilator B.i).mkQ w +
        (B.enlargedTranslation (cocharacterMapReal j z)).1 = d
      rw [hred, add_zero, hw]
    · have h := (EnlargedCentral.equiv v G).injective ((hcentral z).trans hz)
      change (B.enlargedTranslation w).2 + (B.enlargedTranslation (cocharacterMapReal j z)).2 = c
      rw [h, add_sub_cancel]

private theorem exists_enlargedChart (B : IntegerValuationBuildingData v G)
    (x : B.EnlargedBuilding) :
    ∃ (g : rationalPoints G) (z : B.EnlargedApartment), B.enlargedTranslatedApartmentMap g z = x := by
  obtain ⟨g, a, ha⟩ := B.exists_smul_apartmentMap x.1
  exact ⟨g, (a, g⁻¹ • x.2), Prod.ext ha (smul_inv_smul g x.2)⟩

private theorem enlargedChart_mul (k g : rationalPoints G) (z : B.EnlargedApartment) :
    B.enlargedTranslatedApartmentMap (k * g) z = k • B.enlargedTranslatedApartmentMap g z :=
  mul_smul _ _ _

private theorem conj_normalizer_smul_enlargedChart (g : rationalPoints G)
    (n : normalizerPoints B.i) (z : B.EnlargedApartment) :
    (g * (n : rationalPoints G) * g⁻¹) • B.enlargedTranslatedApartmentMap g z =
      B.enlargedTranslatedApartmentMap g (n • z) := by
  rw [← enlargedChart_mul, mul_assoc, inv_mul_cancel, mul_one, enlargedChart_mul]
  exact congrArg (g • ·) (Prod.ext (B.normalizer_smul_apartmentMap n z.1) rfl)

private theorem isAdaptedPair_of_isAdmissibleEnlargedMap
    {f : G ⟶ H} {A : CommGroupScheme (Spec (CommRingCat.of k))} {aG : A.toGrp ⟶ G}
    (haG : IsSplitComponent aG) (hV : Function.Surjective B.enlargedTranslation)
    {θ : B.EnlargedBuilding → C.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B C f θ) (x : B.EnlargedBuilding) :
    IsAdaptedPair B C f aG x (θ x) := by
  have hadapt (g : rationalPoints G) (x₀ : B.EnlargedApartment)
      (hx : B.enlargedTranslatedApartmentMap g x₀ = x) :
      ∃ (h : rationalPoints H) (φ : B.S ⟶ C.S) (y₀ : C.EnlargedApartment),
        C.enlargedTranslatedApartmentMap h y₀ = θ x ∧ IsAdaptedChart B C f g x₀ h φ y₀ := by
    obtain ⟨h, φ, hφ, a, ha, haff⟩ := hθ.apartment g
    have htranslate (w : V B.S) :
        θ (B.enlargedTranslatedApartmentMap g (B.enlargedTranslation w +ᵥ x₀)) =
          C.enlargedChartTranslate h φ (a x₀) w := by
      rw [ha, haff]
      rfl
    refine ⟨h, φ, a x₀, by rw [← ha, hx], ⟨hφ, ?_, ?_, ?_⟩⟩
    · intro n
      obtain ⟨w, hw⟩ := hV (n • x₀ -ᵥ x₀)
      have he : B.enlargedTranslation w +ᵥ x₀ = n • x₀ := by rw [hw, vsub_vadd]
      refine ⟨w, ?_⟩
      rw [← ha x₀, ← htranslate, ← hθ.map_smul, conj_normalizer_smul_enlargedChart, he]
    · intro n w w' hn
      rw [← htranslate w, ← htranslate w', ← hθ.map_smul, conj_normalizer_smul_enlargedChart, hn]
    · intro w g' hg'
      change g' • B.enlargedTranslatedApartmentMap g (B.enlargedTranslation w +ᵥ x₀) = _ at hg'
      change rationalPoints.map f g' • C.enlargedChartTranslate h φ (a x₀) w = _
      rw [← htranslate, ← hθ.map_smul, hg']
  obtain ⟨g, x₀, hx⟩ := exists_enlargedChart B x
  obtain ⟨h, φ, y₀, hy, hchart⟩ := hadapt g x₀ hx
  obtain ⟨j, hj, -, -⟩ := haG.exists_commFactor_of_isMaximalSplitTorus B.isMaximalSplitTorus
  refine ⟨⟨h, j ≫ φ, ?_, ⟨y₀, hy⟩⟩, hadapt⟩
  have hφ := hchart.isChartTorusMap
  unfold IsChartTorusMap at hφ
  change aG ≫ f = (CommGroupScheme.groupHom j ≫ CommGroupScheme.groupHom φ) ≫
    C.i ≫ (H.innerIso h).hom
  rw [Category.assoc, ← hφ, ← Category.assoc, hj, ← Category.assoc,
    haG.isCentralSplitTorus.isCentral.comp_innerIso_hom]

private theorem cocharacter_injective_of_chartTorusMap {f : G ⟶ H} (hf : IsClosedSubgroup f)
    {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ C.S}
    (hφ : IsChartTorusMap B C f g h φ) : Function.Injective (cocharacterMapReal φ) := by
  unfold IsChartTorusMap at hφ
  have hcomp : IsClosedSubgroup (B.i ≫ (G.innerIso g).hom ≫ f) :=
    B.isMaximalSplitTorus.1.2.comp ((IsClosedSubgroup.of_iso (G.innerIso g)).comp hf)
  have hclosed : IsClosedSubgroup (CommGroupScheme.groupHom φ) :=
    IsClosedSubgroup.of_comp
      (C.isMaximalSplitTorus.1.2.comp_iso (H.innerIso h)) (hφ ▸ hcomp)
  let : Mono (CommGroupScheme.groupHom φ).hom.hom.left := hclosed.mono
  exact cocharacterMapReal_injective φ

private theorem enlargedChart_injective (C : IntegerValuationBuildingData v H)
    (h : rationalPoints H) : Function.Injective (C.enlargedTranslatedApartmentMap h) := by
  intro a b hab
  have hbase := smul_left_cancel h hab
  have hc : a.2 = b.2 := congrArg (Prod.snd : C.EnlargedBuilding → EnlargedCentral v H) hbase
  exact Prod.ext
    (C.apartment.apartmentMap_injective C.isConnectedReductive C.isMaximalSplitTorus
      (congrArg Prod.fst hbase)) hc

private theorem admissibleEnlarged_injective (hcommon : B.apartment.HasCommonApartments)
    (hB : Function.Surjective B.enlargedTranslation) (hC : Function.Injective C.enlargedTranslation)
    {f : G ⟶ H} (hf : IsClosedSubgroup f) {θ : B.EnlargedBuilding → C.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B C f θ) : Function.Injective θ := by
  rintro ⟨x, c⟩ ⟨y, d⟩ hxy
  obtain ⟨g, a, b, ha, hb⟩ := hcommon x y
  let p : B.EnlargedApartment := (a, g⁻¹ • c)
  let q : B.EnlargedApartment := (b, g⁻¹ • d)
  have hp : B.enlargedTranslatedApartmentMap g p = (x, c) := Prod.ext ha (smul_inv_smul _ _)
  have hq : B.enlargedTranslatedApartmentMap g q = (y, d) := Prod.ext hb (smul_inv_smul _ _)
  obtain ⟨h, φ, hφ, aMap, hchart, haff⟩ := hθ.apartment g
  rw [← hp, ← hq, hchart, hchart] at hxy
  have hcoord := enlargedChart_injective C h hxy
  obtain ⟨w, hw⟩ := hB (q -ᵥ p)
  have ht : B.enlargedTranslation w +ᵥ p = q := by rw [hw, vsub_vadd]
  have he := haff w p
  rw [ht, ← hcoord] at he
  have hzero : C.enlargedTranslation (cocharacterMapReal φ w) = 0 :=
    vadd_right_cancel (aMap p) (by simpa only [zero_vadd] using he.symm)
  have hwzero : w = 0 := by
    apply cocharacter_injective_of_chartTorusMap hf hφ
    apply hC
    simpa only [map_zero] using hzero
  rw [hwzero, map_zero, zero_vadd] at ht
  rw [← hp, ← hq, ht]

/-- A normalizer matching two reduced coordinates in the quotient also matches
the central coordinates, since the accompanying sharp fixer has zero character valuation. -/
private theorem enlarged_eq_has_normalizer
    {l : rationalPoints G} {a b : B.EnlargedApartment}
    (he : l • ((B.apartmentMap a.1, a.2) : B.EnlargedBuilding) = (B.apartmentMap b.1, b.2)) :
    ∃ n : normalizerPoints B.i, n • a = b := by
  have he₁ : l • B.apartmentMap a.1 = B.apartmentMap b.1 := congrArg Prod.fst he
  have hquot : ApartmentQuotient.mk B.apartment.sharpFixerFamily (l, a.1) =
      ApartmentQuotient.mk B.apartment.sharpFixerFamily (1, b.1) := by
    rw [ApartmentQuotient.mk_eq_smul_apartment B.apartment.sharpFixerFamily l]
    exact he₁
  obtain ⟨n, hn, hp⟩ := (ApartmentQuotient.mk_eq_mk_iff _ _ _ _ _).mp hquot
  change l⁻¹ * 1 * (n : rationalPoints G) ∈ B.sharpFixer {a.1} at hp
  rw [mul_one] at hp
  have hp' := B.sharpFixer_le_characterValuationKernel {a.1} hp
  rw [← realCharacterValuation_ker] at hp'
  change valuationHom v G (l⁻¹ * (n : rationalPoints G)) = 1 at hp'
  have hc : (l⁻¹ * (n : rationalPoints G)) • a.2 = a.2 := by
    change a.2 - (valuationHom v G (l⁻¹ * (n : rationalPoints G))).toAdd = a.2
    rw [hp', toAdd_one, sub_zero]
  have he₂ : l • a.2 = b.2 := congrArg Prod.snd he
  refine ⟨n, Prod.ext hn ?_⟩
  change (n : rationalPoints G) • a.2 = b.2
  rw [← he₂, ← mul_inv_cancel_left l (n : rationalPoints G), mul_smul, hc]

private theorem chartTorusMap_mul
    {f : G ⟶ H} {g : rationalPoints G} {h : rationalPoints H} {φ : B.S ⟶ C.S}
    (hφ : IsChartTorusMap B C f g h φ) (l : rationalPoints G) :
    IsChartTorusMap B C f (l * g) (rationalPoints.map f l * h) φ := by
  unfold IsChartTorusMap at hφ ⊢
  rw [innerIso_mul_hom, innerIso_mul_hom, Category.assoc, innerIso_hom_comp f l, reassoc_of% hφ]
  rfl

private theorem exists_admissible_of_adapted (hV : Function.Bijective B.enlargedTranslation)
    {f : G ⟶ H} {A : CommGroupScheme (Spec (CommRingCat.of k))} {aG : A.toGrp ⟶ G}
    {x : B.EnlargedBuilding} {y : C.EnlargedBuilding} (had : IsAdaptedPair B C f aG x y) :
    ∃ θ : B.EnlargedBuilding → C.EnlargedBuilding, IsAdmissibleEnlargedMap B C f θ ∧ θ x = y := by
  classical
  obtain ⟨g, x₀, hx⟩ := exists_enlargedChart B x
  obtain ⟨h, φ, y₀, hy, hA⟩ := had.isAdaptedChart g x₀ hx
  let L : V B.S ≃ₗ[ℝ] (TranslationSpace B.i × EnlargedCentral v G) :=
    LinearEquiv.ofBijective B.enlargedTranslation hV
  let a (z : B.EnlargedApartment) : C.EnlargedApartment :=
    C.enlargedTranslation (cocharacterMapReal φ (L.symm (z -ᵥ x₀))) +ᵥ y₀
  have hzero : a x₀ = y₀ := by simp [a]
  have ha (w : V B.S) (z : B.EnlargedApartment) :
      a (B.enlargedTranslation w +ᵥ z) =
        C.enlargedTranslation (cocharacterMapReal φ w) +ᵥ a z := by
    dsimp only [a]
    rw [vadd_vsub_assoc, map_add, show B.enlargedTranslation w = L w from rfl,
      L.symm_apply_apply, map_add, map_add, vadd_vadd]
  have hcoord (z : B.EnlargedApartment) : ∃ w, B.enlargedTranslation w +ᵥ x₀ = z := by
    refine ⟨L.symm (z -ᵥ x₀), ?_⟩
    change L (L.symm (z -ᵥ x₀)) +ᵥ x₀ = z
    rw [L.apply_symm_apply, vsub_vadd]
  have hcompat (l l' : rationalPoints G) (z z' : B.EnlargedApartment)
      (he : l • B.enlargedTranslatedApartmentMap g z =
        l' • B.enlargedTranslatedApartmentMap g z') :
      rationalPoints.map f l • C.enlargedTranslatedApartmentMap h (a z) =
        rationalPoints.map f l' • C.enlargedTranslatedApartmentMap h (a z') := by
    let t := l'⁻¹ * l
    have ht : t • B.enlargedTranslatedApartmentMap g z = B.enlargedTranslatedApartmentMap g z' := by
      rw [show t = l'⁻¹ * l from rfl, mul_smul, he, inv_smul_smul]
    have hbase : (g⁻¹ * (t * g)) •
        ((B.apartmentMap z.1, z.2) : B.EnlargedBuilding) = (B.apartmentMap z'.1, z'.2) := by
      rw [mul_smul, mul_smul]
      change g⁻¹ • (t • B.enlargedTranslatedApartmentMap g z) = _
      rw [ht, enlargedTranslatedApartmentMap, inv_smul_smul]
    obtain ⟨n, hn⟩ := enlarged_eq_has_normalizer (B := B) (a := z) (b := z') hbase
    let n' := g * (n : rationalPoints G) * g⁻¹
    have hn' : n' • B.enlargedTranslatedApartmentMap g z =
        B.enlargedTranslatedApartmentMap g z' := by
      rw [conj_normalizer_smul_enlargedChart g n, hn]
    have hfix : n'⁻¹ * t ∈ B.enlargedStabilizer (B.enlargedTranslatedApartmentMap g z) := by
      change (n'⁻¹ * t) • B.enlargedTranslatedApartmentMap g z = B.enlargedTranslatedApartmentMap g z
      rw [mul_smul, ht, ← hn', inv_smul_smul]
    obtain ⟨w, rfl⟩ := hcoord z
    obtain ⟨w', rfl⟩ := hcoord z'
    rw [ha, ha, hzero]
    change rationalPoints.map f l • C.enlargedChartTranslate h φ y₀ w =
      rationalPoints.map f l' • C.enlargedChartTranslate h φ y₀ w'
    have hf_fix : rationalPoints.map f (n'⁻¹ * t) • C.enlargedChartTranslate h φ y₀ w =
        C.enlargedChartTranslate h φ y₀ w :=
      hA.stabilizer_le w hfix
    have hf_t : rationalPoints.map f t • C.enlargedChartTranslate h φ y₀ w =
        C.enlargedChartTranslate h φ y₀ w' := by
      calc
        _ = rationalPoints.map f (n' * (n'⁻¹ * t)) • C.enlargedChartTranslate h φ y₀ w := by
          rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, mul_smul, hf_fix, hA.normalizer_equivariant n w w' hn]
    calc
      _ = rationalPoints.map f (l' * t) • C.enlargedChartTranslate h φ y₀ w := by
        rw [show l' * t = l from mul_inv_cancel_left _ _]
      _ = _ := by rw [map_mul, mul_smul, hf_t]
  have hcover (b : B.EnlargedBuilding) :
      ∃ (l : rationalPoints G) (z : B.EnlargedApartment),
        l • B.enlargedTranslatedApartmentMap g z = b := by
    obtain ⟨g', z, hz⟩ := exists_enlargedChart B b
    refine ⟨g' * g⁻¹, z, ?_⟩
    rw [← enlargedChart_mul, inv_mul_cancel_right, hz]
  choose l z hz using fun b => hcover b
  let θ (b : B.EnlargedBuilding) :=
    rationalPoints.map f (l b) • C.enlargedTranslatedApartmentMap h (a (z b))
  have heval (l' : rationalPoints G) (z' : B.EnlargedApartment) :
      θ (l' • B.enlargedTranslatedApartmentMap g z') =
        rationalPoints.map f l' • C.enlargedTranslatedApartmentMap h (a z') :=
    hcompat _ _ _ _ (hz _)
  refine ⟨θ, ⟨?_, ?_⟩, ?_⟩
  · intro l' b
    obtain ⟨m, z', rfl⟩ := hcover b
    rw [← mul_smul, heval, heval, map_mul, mul_smul]
  · intro g'
    let l' := g' * g⁻¹
    have hl : l' * g = g' := inv_mul_cancel_right _ _
    have hc := chartTorusMap_mul hA.isChartTorusMap l'
    rw [hl] at hc
    refine ⟨_, φ, hc, a, ?_, ha⟩
    intro z'
    rw [← hl, enlargedChart_mul, heval, enlargedChart_mul]
  · have he := heval 1 x₀
    rw [one_smul, hx, map_one, one_smul, hzero, hy] at he
    exact he

/-- Evaluating a cocharacter at an order-one unit acts by its negative on the
enlarged apartment, with the same sign on the reduced and central factors. -/
private theorem cocharacter_smul_enlargedChart (g : rationalPoints G) (t : kˣ)
    (ht : order v t = 1) (ν : cocharacterLattice B.S) (z : B.EnlargedApartment) :
    (g * rationalPoints.map B.i (CocharacterUniformizer.cocharacterPoints k B.S ν t) * g⁻¹) •
        B.enlargedTranslatedApartmentMap g z =
      B.enlargedTranslatedApartmentMap g (B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν) +ᵥ z) := by
  let s := CocharacterUniformizer.cocharacterPoints k B.S ν t
  let w := B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν) +ᵥ z
  rw [← enlargedChart_mul, mul_assoc, inv_mul_cancel, mul_one, enlargedChart_mul]
  change g • (rationalPoints.map B.i s • ((B.apartmentMap z.1, z.2) : B.EnlargedBuilding)) =
    g • ((B.apartmentMap w.1, w.2) : B.EnlargedBuilding)
  apply congrArg (g • ·)
  apply Prod.ext
  · change rationalPoints.map B.i s • B.apartmentMap z.1 =
      B.apartmentMap
        ((Submodule.Quotient.mk ((-1 : ℝ) ⊗ₜ[ℤ] ν) : TranslationSpace B.i) +ᵥ z.1)
    have hp : rationalPoints.map B.i s =
        rationalPoints.map B.centralizer.j (B.cocharacterCentralizerPoint ν t) := by
      calc
        _ = rationalPoints.map (B.centralizer.s ≫ B.centralizer.j) s :=
          congrArg (fun f : B.S.toGrp ⟶ G => rationalPoints.map f s) B.centralizer.comp_eq.symm
        _ = _ := by
          simp only [cocharacterCentralizerPoint, rationalPoints.map_apply, Grp.comp_hom_hom,
            Category.assoc, s]
    rw [hp, B.centralizer_smul_apartmentMap, B.translation_cocharacterCentralizerPoint, ht]
  · change rationalPoints.map B.i s • z.2 =
      (B.enlargedTranslation ((-1 : ℝ) ⊗ₜ[ℤ] ν)).2 + z.2
    apply (EnlargedCentral.equiv v G).injective
    apply AddMonoidHom.ext
    intro χ
    have hχ : (rationalCharacters.equivCharacterLattice B.S).symm
        (Cartan.characterRestriction B.i χ) = characterRestrict B.i χ := by
      simp [Cartan.characterRestriction]
    rw [EnlargedCentral.smul_apply, ← rationalCharacterEval_characterRestrict B.i]
    change EnlargedCentral.equiv v G z.2 χ -
        order v (rationalCharacterEval (characterRestrict B.i χ)
          (CocharacterUniformizer.cocharacterPoints k B.S ν t)) =
      eval B.S (Cartan.characterRestriction B.i χ) ((-1 : ℝ) ⊗ₜ[ℤ] ν) +
        EnlargedCentral.equiv v G z.2 χ
    rw [← hχ, CocharacterUniformizer.rationalCharacterEval_cocharacterPoints,
      order_zpow, ht, eval_tmul]
    ring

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
  · have hline (l : rationalPoints H) (c d : EnlargedCentral v H) :
        l • AffineMap.lineMap c d t = AffineMap.lineMap (l • c) (l • d) t := by
      let δ := -(valuationHom v H l).toAdd
      have hδ (c : EnlargedCentral v H) : l • c = δ +ᵥ c := by
        change c - (valuationHom v H l).toAdd = -(valuationHom v H l).toAdd + c
        rw [sub_eq_add_neg, add_comm]
      simpa only [hδ] using AffineMap.vadd_lineMap δ c d t
    change h • (AffineMap.lineMap a b t).2 = h' • (AffineMap.lineMap a' b' t).2
    rw [AffineMap.snd_lineMap, AffineMap.snd_lineMap, hline, hline,
      show h • a.2 = h' • a'.2 from congrArg Prod.snd ha,
      show h • b.2 = h' • b'.2 from congrArg Prod.snd hb]

private theorem mem_of_convex_of_lattice {M : Type u} [AddCommGroup M]
    {s : Set (ℝ ⊗[ℤ] M)} (hs : Convex ℝ s)
    (hM : ∀ ν : M, (1 : ℝ) ⊗ₜ[ℤ] ν ∈ s) (w : ℝ ⊗[ℤ] M) : w ∈ s := by
  have hline (ν : M) (r : ℝ) : r ⊗ₜ[ℤ] ν ∈ s := by
    have hi (n : ℤ) : (n : ℝ) • ((1 : ℝ) ⊗ₜ[ℤ] ν) ∈ s := by
      simpa only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul,
        smul_eq_mul, mul_one] using hM (n • ν)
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
  simpa only [one_smul] using hall w 1

private theorem admissible_eq_of_eq_at
    (hV : Function.Surjective B.enlargedTranslation) (t : kˣ) (ht : order v t = 1)
    {f : G ⟶ H} {θ θ' : B.EnlargedBuilding → C.EnlargedBuilding}
    (hθ : IsAdmissibleEnlargedMap B C f θ) (hθ' : IsAdmissibleEnlargedMap B C f θ')
    {x : B.EnlargedBuilding} (he : θ x = θ' x) : θ = θ' := by
  obtain ⟨g, x₀, hx⟩ := exists_enlargedChart B x
  obtain ⟨h, φ, -, p, hp, hpaff⟩ := hθ.apartment g
  obtain ⟨h', φ', -, q, hq, hqaff⟩ := hθ'.apartment g
  let d (w : V B.S) := B.enlargedTranslatedApartmentMap g (B.enlargedTranslation w +ᵥ x₀)
  let s : Set (V B.S) := {w | θ (d w) = θ' (d w)}
  have hs : Convex ℝ s := by
    intro w hw z hz a b ha hb hab
    have hcomb : a • w + b • z = AffineMap.lineMap w z b := by
      rw [AffineMap.lineMap_apply_module, show 1 - b = a by linarith]
    have hshift (ψ : B.S ⟶ C.S) (c : C.EnlargedApartment) :
        C.enlargedTranslation (cocharacterMapReal ψ (AffineMap.lineMap w z b)) +ᵥ c =
          AffineMap.lineMap (C.enlargedTranslation (cocharacterMapReal ψ w) +ᵥ c)
            (C.enlargedTranslation (cocharacterMapReal ψ z) +ᵥ c) b :=
      ((AffineEquiv.vaddConst ℝ c).toAffineMap.comp
        (C.enlargedTranslation.comp (cocharacterMapReal ψ)).toAffineMap).apply_lineMap _ _ _
    change θ (d w) = θ' (d w) at hw
    change θ (d z) = θ' (d z) at hz
    change θ (d (a • w + b • z)) = θ' (d (a • w + b • z))
    rw [hcomb]
    simp only [d, hp, hq, hpaff, hqaff] at hw hz ⊢
    rw [hshift, hshift]
    exact enlargedTranslatedApartmentMap_lineMap_of_two_eq hw hz hb (by linarith)
  have hM (ν : cocharacterLattice B.S) : (1 : ℝ) ⊗ₜ[ℤ] ν ∈ s := by
    change θ (d ((1 : ℝ) ⊗ₜ[ℤ] ν)) = θ' (d ((1 : ℝ) ⊗ₜ[ℤ] ν))
    have hdisp : (-1 : ℝ) ⊗ₜ[ℤ] (-ν) = (1 : ℝ) ⊗ₜ[ℤ] ν := by
      rw [TensorProduct.tmul_neg, ← TensorProduct.neg_tmul, neg_neg]
    have hl := cocharacter_smul_enlargedChart g t ht (-ν) x₀
    rw [hdisp, hx] at hl
    change _ • x = d ((1 : ℝ) ⊗ₜ[ℤ] ν) at hl
    rw [← hl, hθ.map_smul, hθ'.map_smul, he]
  funext b
  obtain ⟨g', z, rfl⟩ := exists_enlargedChart B b
  let l := g' * g⁻¹
  have hl : l * g = g' := inv_mul_cancel_right _ _
  obtain ⟨w, hw⟩ := hV (z -ᵥ x₀)
  have hz : d w = B.enlargedTranslatedApartmentMap g z := by
    dsimp only [d]
    rw [hw, vsub_vadd]
  have hw' : θ (d w) = θ' (d w) := mem_of_convex_of_lattice hs hM w
  rw [← hl, enlargedChart_mul, hθ.map_smul, hθ'.map_smul, ← hz, hw']

end IntegerValuationBuildingData

open IntegerValuationBuildingData

/-- KP Propositions 14.6.1 and 14.6.2(2), with injectivity, for the supplied
enlarged buildings over the maximal unramified extension. -/
theorem unramifiedAdaptedEmbedding : UnramifiedAdaptedEmbeddingStatement.{u} := by
  intro F _ _ _ _ G H _ _ f hf B C A aG haG
  have hunit := MaximalUnramified.exists_order_eq_one F
  have hcommon := B.hasCommonApartments hunit
  have hB := enlargedTranslation_bijective B haG
  obtain ⟨_, _, haH⟩ := (splitComponentStatement (inertiaFixedField F) H C.isConnectedReductive).1
  have hC := enlargedTranslation_bijective C haH
  refine ⟨?_, ?_⟩
  · intro θ hθ
    exact ⟨admissibleEnlarged_injective hcommon hB.2 hC.1 hf hθ,
      isAdaptedPair_of_isAdmissibleEnlargedMap haG hB.2 hθ⟩
  · intro x y had
    obtain ⟨θ, hθ, hxy⟩ := exists_admissible_of_adapted hB had
    obtain ⟨t, ht⟩ := hunit
    refine ⟨θ, ⟨hθ, hxy⟩, ?_⟩
    intro θ' hθ'
    exact admissible_eq_of_eq_at hB.2 t ht hθ'.1 hθ (hθ'.2.trans hxy.symm)

end Langlands.Geometry.Building
