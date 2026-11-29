import Langlands.Geometry.Building.SU3Regression.RootsAndBuilding
import Langlands.Geometry.Building.SU3Regression.CentralizerNormValues
import Langlands.Geometry.Building.SU3CoordinateAffineRootBasePoints
import Langlands.Geometry.Building.AlgebraicSU3RootCoordinatesExistenceProof
import Langlands.Geometry.Building.IntegerValuationLocalComparison
import Langlands.Geometry.Building.CentralizerCoordinateCompatibility
import Langlands.Geometry.Building.AlgebraicRankOneCoordinateCalibration
import Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots
import Langlands.GroupScheme.Examples.SU3RootParametersTowerValuation
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.Representation.Plancherel.LocalFieldUnits

/-!
# The quasi-split `SU_3`: affine roots (proof)

This module proves `SU3AffineRootsStatement` as `su3AffineRoots` (KP Corollary 3.2.6). For a
valuation building datum of `G = HermitianRoot.SchemeModel.groupScheme F E H w hw` the maximal
split torus is conjugate to the diagonal torus `t ↦ diag(t, 1, t⁻¹)`. That gives the relative
roots `±b, ±2b`, the torus property of the centralizer and SU_3 rank-one coordinates for `b`.
The values of the coordinate valuation are computed through the character `conjCharacter` of the
centralizer. In the unramified case they are integers, and in the ramified case they form a
ramified quadratic valuation. The base-point theorems of
`Langlands.Geometry.Building.SU3CoordinateAffineRootBasePoints` then give the two shapes of the
affine roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

/-! ### The valuation ring of a local field -/

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The valuation ring of the normalized valuation of a nonarchimedean local field is a
Henselian local ring. -/
theorem normalizedMultiplicativeValuation_isHenselian :
    HenselianLocalRing (FML.normalizedMultiplicativeValuation F).valuationSubring := by
  have hE : (FML.normalizedMultiplicativeValuation F).IsEquiv (ValuativeRel.valuation F) :=
    Valuation.isEquiv_map_self_of_strictMono _
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).injective
  rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp hE]
  change HenselianLocalRing 𝒪[F]
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  refine { is_henselian := ?_ }
  intro f hf a₀ hroot hder
  exact HenselianRing.is_henselian f hf a₀ hroot
    (hder.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[F])))

/-- A uniformizer: a unit of normalized order one. -/
theorem exists_fieldOrderUnits_eq_one :
    ∃ ϖ : Fˣ, -WithZero.log (FML.normalizedMultiplicativeValuation F (ϖ : F)) = 1 := by
  obtain ⟨ϖ, hϖ⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  exact ⟨ϖ, by rw [← Plancherel.fieldOrderUnits_toAdd, hϖ, toAdd_ofAdd]⟩

end LocalField

/-! ### Transport of affine-root descriptions along the order identification -/

theorem KPApartmentData.exists_affineRoots_of_reindexOrder {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] {ω ω' : kˣ → ℝ}
    (D : KPApartmentData i ω) (h : ω = ω')
    (Q : (TranslationSpace i →ₗ[ℝ] ℝ) → ℝ → Prop)
    (hD : ∃ x₀ : (D.reindexOrder h).Apartment, ∀ ψ : (D.reindexOrder h).Apartment →ᵃ[ℝ] ℝ,
      ψ ∈ (D.reindexOrder h).affineRoots ↔ Q ψ.linear (ψ x₀)) :
    ∃ x₀ : D.Apartment, ∀ ψ : D.Apartment →ᵃ[ℝ] ℝ, ψ ∈ D.affineRoots ↔ Q ψ.linear (ψ x₀) := by
  subst h
  exact hD

/-! ### A Weyl relation for diagonal matrices over the base -/

theorem _root_.Langlands.GroupScheme.SU3Root.diagonal_mul_weylElement_mul_diagonal
    {A : Type*} [CommRing A] (c : SU3Root.RingInvolution A) (t : Aˣ) (ht : c.bar (t : A) = t) :
    SU3Root.diagonal c t * SU3Root.weylElement * SU3Root.diagonal c t =
      SU3Root.weylElement := by
  have ht' : c.bar (↑t⁻¹ : A) = ↑t⁻¹ := by
    have h : (t : A) * c.bar (↑t⁻¹ : A) = 1 := by
      rw [← ht, ← map_mul, Units.mul_inv, map_one]
    calc c.bar (↑t⁻¹ : A) = ↑t⁻¹ * ((t : A) * c.bar (↑t⁻¹ : A)) := by simp
      _ = ↑t⁻¹ := by rw [h, mul_one]
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, SU3Root.diagonalEntries, SU3Root.gram, ht, ht']

/-! ### The affine roots -/

section Affine

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

set_option maxHeartbeats 1600000 in
/-- **Affine roots of `SU_3`** for every valuation building datum of the weighted Hermitian
`SU_3` (KP Corollary 3.2.6). -/
theorem su3AffineRoots_of_base
    (B : ValuationBuildingData (HermitianRoot.SchemeModel.groupScheme F E H w hw)) :
    (IsUnramifiedLocalQuadratic F E → ∃ x₀ : B.Apartment, B.IsUnramifiedSU3BasePoint x₀) ∧
      (IsRamifiedLocalQuadratic F E →
        ∃ (a : characterLattice B.S) (x₀ : B.Apartment),
          relativeRoots B.i = {a, -a, 2 • a, -(2 • a)} ∧ B.IsRamifiedSU3BasePoint a x₀) := by
  classical
  have hG := B.isConnectedReductive
  have hi := B.isMaximalSplitTorus
  let Z := B.centralizer
  have : IsAffineHom B.S.toGrp.X.hom := hi.isSplitSubtorus.1.isAffineHom
  have : IsAffine B.S.toGrp.X.left := isAffine_of_isAffineHom B.S.toGrp.X.hom
  have : IsAffine (HermitianRoot.SchemeModel.groupScheme F E H w hw).X.left :=
    isAffine_of_isAffineHom (HermitianRoot.SchemeModel.groupScheme F E H w hw).X.hom
  have : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  have : IsAffine Z.Z.X.left := isAffine_of_isAffineHom Z.j.hom.hom.left
  have : FiniteDimensional F E :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  -- Conjugate `S` onto the split diagonal torus.
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy F _ hG).1 B.S (Gm (Spec (CommRingCat.of F)))
    B.i (HermitianRoot.SchemeModel.cocharacter F E H w hw) hi
    (HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter F E H w hw)
  have hZ : IsTorus Z.Z := HermitianRoot.SchemeModel.isTorus_of_isRepresentedBy_torusCentralizer
    (HermitianRoot.SchemeModel.isRepresentedBy_conj Z g e he)
  set b := HermitianRoot.SchemeModel.conjRoot e with hbdef
  -- The relative roots are `±b, ±2b`.
  let σ : B.S ≅ Gm (Spec (CommRingCat.of F)) :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hσ : B.i ≫ ((HermitianRoot.SchemeModel.groupScheme F E H w hw).innerIso g).hom =
      CommGroupScheme.groupHom σ.hom ≫ HermitianRoot.SchemeModel.cocharacter F E H w hw := he
  have himg := relativeRoots_image_of_transport σ _ hσ
  rw [HermitianRoot.SchemeModel.relativeRoots_cocharacter] at himg
  let c := characterLattice.congr σ
  have ha : c.symm (𝟙 (Gm (Spec (CommRingCat.of F)))) = -b := by
    change σ.hom ≫ 𝟙 _ = -(-(Additive.ofMul e.hom : rationalCharacters B.S.toGrp))
    rw [Category.comp_id, neg_neg]
  have hmem : ∀ χ : characterLattice B.S, χ ∈ relativeRoots B.i ↔
      χ = b ∨ χ = -b ∨ χ = 2 • b ∨ χ = -(2 • b) := by
    intro χ
    have h1 : χ ∈ relativeRoots B.i ↔ c χ ∈ c '' relativeRoots B.i :=
      (c.injective.mem_set_image).symm
    rw [h1, himg]
    have e' : ∀ ψ : characterLattice (Gm (Spec (CommRingCat.of F))),
        c χ = ψ ↔ χ = c.symm ψ := fun ψ => c.eq_symm_apply.symm
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, e', map_neg, map_nsmul, ha, neg_neg,
      smul_neg]
    tauto
  have hroots_eq : relativeRoots B.i = {b, -b, 2 • b, -(2 • b)} := by
    ext χ
    rw [hmem]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hb : b ∈ relativeRoots B.i := (hmem b).2 (Or.inl rfl)
  have h2b : 2 • b ∈ relativeRoots B.i := (hmem _).2 (Or.inr (Or.inr (Or.inl rfl)))
  have hroots : ∀ c' ∈ relativeRoots B.i, c' = b ∨ c' = -b ∨ c' = 2 • b ∨ c' = -(2 • b) :=
    fun c' h => (hmem c').1 h
  have hcb : gmEndEquiv F (c b) = -1 := by
    rw [← neg_neg b, ← ha, map_neg, c.apply_symm_apply, map_neg, gmEndEquiv_id]
  have hind : b ∈ RelativeRoot.indivisibleRoots B.i := by
    refine ⟨hb, ?_⟩
    intro c' hc' m hm hmc
    have hv := congrArg (fun χ => gmEndEquiv F (c χ)) hmc
    simp only [map_nsmul, hcb, nsmul_eq_mul] at hv
    rcases hroots c' hc' with rfl | rfl | rfl | rfl <;>
      simp only [map_neg, map_nsmul, hcb, nsmul_eq_mul, smul_neg] at hv <;> omega
  -- Rank-one coordinates for `b`.
  have : IsAffine (Z.asTorus hZ).toGrp.X.left := ‹IsAffine Z.Z.X.left›
  obtain ⟨C, hn⟩ := algebraicSU3RootCoordinatesExistence F _ hG B.S (Z.asTorus hZ) B.i Z.j Z.s hi
    hZ Z.isRepresentedBy Z.comp_eq b hind h2b
  -- The coordinate valuation.
  set v := FML.normalizedMultiplicativeValuation F with hvdef
  have hH := normalizedMultiplicativeValuation_isHenselian F
  set wC := FieldTheory.henselianSeparableAddValuation v hH C.extension with hwCdef
  have hwc : IntegerValuation.IsNormCalibrated v wC :=
    IntegerValuation.isNormCalibrated_henselianSeparableAddValuation hH C.extension
  have hbar : ∀ t, wC ((SU3Root.fieldInvolution C.base C.extension).bar t) = wC t :=
    SU3Root.henselianSeparableAddValuation_quadratic_bar F C.base C.extension v hH
  let A := B.apartment.reindexOrder (IntegerValuation.order_normalized F).symm
  have hA : IntegerValuation.IsOmegaCompatible v A Z :=
    (KPApartmentData.isOmegaCompatible_normalized F B.apartment Z).2 B.isOmegaCompatible
  -- The values of the coordinate valuation through the character of the centralizer.
  set α := HermitianRoot.SchemeModel.conjCharacter Z g e he with hαdef
  have hα := HermitianRoot.SchemeModel.characterRestrict_conjCharacter Z g e he
  have hnorm : ∀ z : rationalPoints Z.Z, IntegerValuation.characterNormOrder v α z =
      ((Plancherel.fieldOrderUnits F (Units.map (Algebra.norm F : E →* F)
        (rationalCharacterEval α (GaloisPointComparison.rationalExtend F E Z.Z z)))).toAdd : ℝ) /
          2 := by
    intro z
    unfold IntegerValuation.characterNormOrder
    rw [IntegerValuation.order_normalized, Algebra.IsQuadraticExtension.finrank_eq_two F E]
    rfl
  have hcoroot : ∀ t : C.extensionˣ, wC (t : C.extension) =
      (IntegerValuation.characterNormOrder v α (C.corootPoint t) : WithTop ℝ) := by
    intro t
    refine (C.eval_corootPoint Z.bijective hwc hbar t).symm.trans ?_
    exact congrArg (fun r : ℝ => (r : WithTop ℝ))
      (IntegerValuation.characterNormOrder_eq_eval v Z.s Z.bijective hα _).symm
  have hchar : ∀ z : rationalPoints Z.Z,
      wC (rationalCharacterEval C.positive.character
        (GaloisPointComparison.rationalExtend F C.extension Z.Z z) : C.extension) =
      (IntegerValuation.characterNormOrder v α z : WithTop ℝ) := by
    intro z
    refine (hwc.apply_rationalCharacterEval C.positive.character z).trans ?_
    exact congrArg (fun r : ℝ => (r : WithTop ℝ))
      ((IntegerValuation.characterNormOrder_eq_eval v Z.s Z.bijective
        C.positive.restriction z).trans
          (IntegerValuation.characterNormOrder_eq_eval v Z.s Z.bijective hα z).symm)
  -- A uniformizer of `F` has coordinate value one.
  obtain ⟨ϖ, hϖ⟩ := exists_fieldOrderUnits_eq_one F
  have hunit : ∃ π : C.base, wC (algebraMap C.base C.extension π) = ((1 : ℝ) : WithTop ℝ) := by
    refine ⟨algebraMap F C.base ϖ, ?_⟩
    rw [← IsScalarTower.algebraMap_apply,
      FieldTheory.henselianSeparableAddValuation_base v hH C.extension ϖ.ne_zero, hϖ]
    norm_num
  constructor
  · intro hU
    have hint : ∀ y : C.extension, y ≠ 0 → ∃ n : ℤ, wC y = ((n : ℝ) : WithTop ℝ) := by
      intro y hy
      obtain ⟨m, hm⟩ := hU (rationalCharacterEval α
        (GaloisPointComparison.rationalExtend F E Z.Z (C.corootPoint (Units.mk0 y hy))))
      refine ⟨m, ?_⟩
      rw [show y = ((Units.mk0 y hy : C.extensionˣ) : C.extension) from rfl, hcoroot, hnorm, hm]
      congr 1
      push_cast
      ring
    obtain ⟨x₀, hx₀⟩ := AlgebraicSU3RootCoordinates.exists_unramifiedBasePoint Z hZ C A hA hG hi
      hb h2b hroots hn hwc hbar hint hunit
    exact KPApartmentData.exists_affineRoots_of_reindexOrder B.apartment _
      (fun l t => ∃ c' : relativeRoots B.i, l = rootForm B.i c' ∧ ∃ n : ℤ, t = n) ⟨x₀, hx₀⟩
  · intro hR
    have hN : SU3Root.IsNormalizedQuadraticValuation C.base C.extension wC :=
      { conjugation_eq := hbar
        base_int := by
          intro a ha
          have ha' : algebraMap C.base C.extension a ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap C.base C.extension).injective).mpr ha
          set t : C.extensionˣ := Units.mk0 (algebraMap C.base C.extension a) ha' with htdef
          have hW : (⟨SU3Root.diagonal (SU3Root.fieldInvolution C.base C.extension) t,
                SU3Root.diagonal_mem_specialUnitarySubgroup
                  (SU3Root.fieldInvolution C.base C.extension) t⟩ :
                SU3Root.specialUnitarySubgroup (SU3Root.fieldInvolution C.base C.extension)) *
              RankOneCoordinateMatrices.su3WeylPoint
                (SU3Root.fieldInvolution C.base C.extension) *
              ⟨SU3Root.diagonal (SU3Root.fieldInvolution C.base C.extension) t,
                SU3Root.diagonal_mem_specialUnitarySubgroup
                  (SU3Root.fieldInvolution C.base C.extension) t⟩ =
              RankOneCoordinateMatrices.su3WeylPoint
                (SU3Root.fieldInvolution C.base C.extension) :=
            Subtype.ext (SU3Root.diagonal_mul_weylElement_mul_diagonal _ t
              ((SU3Root.conjugation C.base C.extension).commutes a))
          have hrel : rationalPoints.map Z.j (C.corootPoint t) *
              C.rho (RankOneCoordinateMatrices.su3WeylPoint
                (SU3Root.fieldInvolution C.base C.extension)) *
              rationalPoints.map Z.j (C.corootPoint t) =
              C.rho (RankOneCoordinateMatrices.su3WeylPoint
                (SU3Root.fieldInvolution C.base C.extension)) := by
            have hm : rationalPoints.map Z.j (C.corootPoint t) =
                C.rho ⟨SU3Root.diagonal (SU3Root.fieldInvolution C.base C.extension) t,
                  SU3Root.diagonal_mem_specialUnitarySubgroup
                    (SU3Root.fieldInvolution C.base C.extension) t⟩ :=
              C.map_corootPoint t
            have hrel0 : C.rho ⟨SU3Root.diagonal (SU3Root.fieldInvolution C.base C.extension) t,
                  SU3Root.diagonal_mem_specialUnitarySubgroup
                    (SU3Root.fieldInvolution C.base C.extension) t⟩ *
                C.rho (RankOneCoordinateMatrices.su3WeylPoint
                  (SU3Root.fieldInvolution C.base C.extension)) *
                C.rho ⟨SU3Root.diagonal (SU3Root.fieldInvolution C.base C.extension) t,
                  SU3Root.diagonal_mem_specialUnitarySubgroup
                    (SU3Root.fieldInvolution C.base C.extension) t⟩ =
                C.rho (RankOneCoordinateMatrices.su3WeylPoint
                  (SU3Root.fieldInvolution C.base C.extension)) := by
              rw [← map_mul, ← map_mul, hW]
            exact (congrArg (fun q => q * C.rho (RankOneCoordinateMatrices.su3WeylPoint
              (SU3Root.fieldInvolution C.base C.extension)) * q) hm).trans hrel0
          obtain ⟨c0, hc0⟩ := HermitianRoot.SchemeModel.exists_norm_conjCharacter_eq_sq Z g e he
            (C.corootPoint t) _ hrel
          refine ⟨(Plancherel.fieldOrderUnits F c0).toAdd, ?_⟩
          rw [show algebraMap C.base C.extension a = ((t : C.extensionˣ) : C.extension) from rfl,
            hcoroot, hnorm, hc0, map_pow, toAdd_pow]
          generalize Multiplicative.toAdd (Plancherel.fieldOrderUnits F c0) = n
          congr 1
          rw [nsmul_eq_mul]
          push_cast
          ring
        exists_one := hunit }
    rcases hN.integral_or_ramified with hint | hram
    · exfalso
      obtain ⟨y, k₀, hk₀⟩ := hR
      obtain ⟨z, hz⟩ := HermitianRoot.SchemeModel.exists_conjCharacter_eval_eq Z g e he y
      obtain ⟨m, hm⟩ := hint _ (rationalCharacterEval C.positive.character
        (GaloisPointComparison.rationalExtend F C.extension Z.Z z)).ne_zero
      rw [hchar, hnorm, hz, hk₀, WithTop.coe_inj] at hm
      push_cast at hm
      have h2 : ((2 * k₀ + 1 : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) := by
        push_cast
        linarith
      have h3 : 2 * k₀ + 1 = 2 * m := by exact_mod_cast h2
      omega
    · obtain ⟨x₀, hx₀⟩ := AlgebraicSU3RootCoordinates.exists_ramifiedBasePoint Z hZ C A hA hG hi
        hb h2b hroots hn hwc hram
      obtain ⟨x₀', hx₀'⟩ := KPApartmentData.exists_affineRoots_of_reindexOrder B.apartment _
        (fun l t => ∃ c' : relativeRoots B.i, l = rootForm B.i c' ∧
          ((((c' : characterLattice B.S) = b ∨ (c' : characterLattice B.S) = -b) ∧
              ∃ n : ℤ, t = (n : ℝ) / 2) ∨
            (((c' : characterLattice B.S) = 2 • b ∨ (c' : characterLattice B.S) = -(2 • b)) ∧
              ∃ n : ℤ, t = (n : ℝ) + 1 / 2))) ⟨x₀, hx₀⟩
      exact ⟨b, x₀', hroots_eq, hx₀'⟩

end Affine

/-- **Affine roots of `SU_3`** (`SU3AffineRootsStatement`, KP Corollary 3.2.6). -/
theorem su3AffineRoots : SU3AffineRootsStatement.{u} := by
  intro F _ _ _ _ E _ _ _ _ H w hw D _
  exact su3AffineRoots_of_base D.base.toValuationBuildingData

end Langlands.Geometry.Building
