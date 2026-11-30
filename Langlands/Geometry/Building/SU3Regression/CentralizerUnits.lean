import Langlands.Geometry.Building.SU3Regression.CentralizerNormValues
import Langlands.Geometry.Building.KPMinimalLeviZeroComparisonProof
import Langlands.GroupScheme.Examples.HermitianRootSimplyConnected
import Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.ClassFieldTheory.Local.QuadraticUnitsIndex

/-!
# The centralizer of the split torus of the quasi-split `SU_3` and its zero subgroup

Let `E/k` be a separable quadratic extension and `G = SU(H)` the Library's weighted Hermitian
`SU_3` (`HermitianRoot.SchemeModel.groupScheme`). For a centralizer datum `Z` of a split torus
`S` conjugate by `g ∈ G(k)` to the diagonal torus `t ↦ diag(t, 1, t⁻¹)`, the character
`conjCharacter Z g e he` of `Z_E` (the last diagonal entry of `g z g⁻¹`) gives an isomorphism
`Z(k) ≅ Eˣ`: the points of `g Z g⁻¹` are the diagonal matrices `diag(σ(y)⁻¹, σ(y) y⁻¹, y)`.

Over a nonarchimedean local field `F`, for a valuation building datum of `G` and a zero datum
relative to its split torus and centralizer, the zero subgroup `Z(F)^0` corresponds under this
isomorphism to the units of `E` whose norm is a unit of `𝒪[F]`: since `G` is simply connected,
`Z(F)^0 = Z(F)^1` (KP Lemma 2.6.27), the common kernel of the valuations of the rational
characters, and the restriction of `conjCharacter` to `S` is a generator `b` of the rank-one
character lattice of `S`, so `v_F(N_{E/F}(y)) = 2⟨b, ν(z)⟩` detects `Z(F)^1`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

open SU3Root
open Langlands.Geometry.Building

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {H : DiagonalForm (fieldInvolution k L) Unit}
  {w : Unit → Lˣ} {hw : ∀ i, (w i : L) = H.weight i}
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ groupScheme k L H w hw}
  (Z : CentralizerDatum i) (g : rationalPoints (groupScheme k L H w hw))
  (e : S.toGrp ≅ (Gm (Spec (CommRingCat.of k))).toGrp)
  (he : i ≫ ((groupScheme k L H w hw).innerIso g).hom = e.hom ≫ cocharacter k L H w hw)

/-- The homomorphism `Z(k) → Lˣ`, `z ↦ conjCharacter(z_L)`: the last diagonal entry of the
matrix of `g z g⁻¹`. -/
def conjCharacterHom : rationalPoints Z.Z →* Lˣ :=
  (rationalCharacterEval (conjCharacter Z g e he)).comp
    (GaloisPointComparison.rationalExtend k L Z.Z)

theorem conjCharacterHom_apply (z : rationalPoints Z.Z) :
    conjCharacterHom Z g e he z = rationalCharacterEval (conjCharacter Z g e he)
      (GaloisPointComparison.rationalExtend k L Z.Z z) := rfl

/-- `conjCharacterHom` is surjective (`exists_conjCharacter_eval_eq`). -/
theorem conjCharacterHom_surjective : Function.Surjective (conjCharacterHom Z g e he) :=
  fun y => exists_conjCharacter_eval_eq Z g e he y

/-- `conjCharacterHom` is injective: if the last diagonal entry `d₃` of the diagonal isometry
`g z g⁻¹ = diag(d₁, d₂, d₃)` is `1`, then `σ(d₁) d₃ = 1` gives `d₁ = 1`, and `det = 1` gives
`d₂ = 1`, so `g z g⁻¹ = 1` and `z = 1`. -/
theorem conjCharacterHom_injective : Function.Injective (conjCharacterHom Z g e he) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  have hj := isRepresentedBy_conj Z g e he
  set P := rationalPoints.map (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom) z with hPdef
  have hP := rationalMatrix_map_eq_diagonal hj z
  have hlast : rationalMatrix k L H w hw P (Sum.inr (Sum.inr ())) (Sum.inr (Sum.inr ())) = 1 := by
    rw [rationalMatrix_map_last hj z]
    exact congrArg Units.val hz
  have hform : PreservesForm H (Matrix.diagonal fun b => rationalMatrix k L H w hw P b b) := by
    rw [← hP]
    exact (rationalMatrixEquiv k L H w hw P).2.1
  obtain ⟨h1, -⟩ := diagonal_preservesForm_relations (weight_ne_zero hw) hform
  rw [hlast, mul_one] at h1
  have hd1 : rationalMatrix k L H w hw P (Sum.inl ()) (Sum.inl ()) = 1 := by
    have h := congrArg (conjugation k L) h1
    rwa [conjugation_involutive k L, map_one] at h
  have hdet : (rationalMatrix k L H w hw P).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact congrArg Units.val (rationalMatrixEquiv k L H w hw P).2.2
  rw [hP, Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type] at hdet
  simp only [Finset.univ_unique, Finset.prod_singleton, PUnit.default_eq_unit] at hdet
  rw [← hPdef, hd1, hlast, one_mul, mul_one] at hdet
  have hM : rationalMatrix k L H w hw P = 1 := by
    rw [hP, ← Matrix.diagonal_one]
    congr 1
    funext a
    rcases a with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · exact hd1
    · exact hdet
    · exact hlast
  have hP1 : P = 1 := by
    apply (rationalMatrixEquiv k L H w hw).injective
    rw [map_one]
    apply Subtype.ext
    apply Units.ext
    exact hM
  have : Mono (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom).hom.hom := hj.1
  exact (cancel_mono (Z.j ≫ ((groupScheme k L H w hw).innerIso g).hom).hom.hom).mp
    (hP1.trans (map_one (rationalPoints.map (Z.j ≫
      ((groupScheme k L H w hw).innerIso g).hom))).symm)

/-- **The centralizer as `Lˣ`.** `conjCharacterHom` is an isomorphism `Z(k) ≅ Lˣ`. -/
def conjCharacterEquiv : rationalPoints Z.Z ≃* Lˣ :=
  MulEquiv.ofBijective (conjCharacterHom Z g e he)
    ⟨conjCharacterHom_injective Z g e he, conjCharacterHom_surjective Z g e he⟩

theorem conjCharacterEquiv_apply (z : rationalPoints Z.Z) :
    conjCharacterEquiv Z g e he z = rationalCharacterEval (conjCharacter Z g e he)
      (GaloisPointComparison.rationalExtend k L Z.Z z) := rfl

end Langlands.GroupScheme.HermitianRoot.SchemeModel

namespace Langlands.Geometry.Building

open Langlands.GroupScheme ClassFieldTheory.Local

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The order `fieldOrderUnits` is the normalized order `normalizedUnitOrder`. -/
theorem fieldOrderUnits_toAdd_eq_normalizedUnitOrder (a : Fˣ) :
    (Plancherel.fieldOrderUnits F a).toAdd = normalizedUnitOrder F (.ofMul a) := by
  rw [Plancherel.fieldOrderUnits_toAdd]
  rfl

theorem order_normalized_eq_normalizedUnitOrder (a : Fˣ) :
    IntegerValuation.order (FML.normalizedMultiplicativeValuation F) a =
      (normalizedUnitOrder F (.ofMul a) : ℝ) := by
  rw [IntegerValuation.order_normalized, ← fieldOrderUnits_toAdd_eq_normalizedUnitOrder]
  rfl

variable {E : Type u} [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
  [Algebra.IsSeparable F E]
  {H : HermitianRoot.DiagonalForm (SU3Root.fieldInvolution F E) Unit} {w : Unit → Eˣ}
  {hw : ∀ i, (w i : E) = H.weight i}

/-- **The zero subgroup of the centralizer of `SU_3`.** For a valuation building datum `B` of the
quasi-split `SU_3` and a zero datum `E₀` relative to its split torus and centralizer `Z`, there
is an isomorphism `φ : Z(F) ≅ Eˣ` carrying `Z(F)^0` onto the units of `E` whose norm is a unit of
`𝒪[F]`. -/
theorem exists_centralizerZero_eq_comap_normIntegerUnits
    (B : ValuationBuildingData (HermitianRoot.SchemeModel.groupScheme F E H w hw))
    (E₀ : ZeroSubgroupDatum B.i B.centralizer.j) :
    ∃ φ : rationalPoints B.centralizer.Z ≃* Eˣ,
      E₀.centralizerZero = (normIntegerUnits F E).comap (φ : rationalPoints B.centralizer.Z →* Eˣ) := by
  classical
  have hG := B.isConnectedReductive
  have hi := B.isMaximalSplitTorus
  let Z := B.centralizer
  have : IsAffineHom B.S.toGrp.X.hom := hi.isSplitSubtorus.1.isAffineHom
  have : IsAffine B.S.toGrp.X.left := isAffine_of_isAffineHom B.S.toGrp.X.hom
  have : IsClosedImmersion Z.j.hom.hom.left := Z.isClosedSubgroup
  have : IsAffine Z.Z.X.left := isAffine_of_isAffineHom Z.j.hom.hom.left
  have : FiniteDimensional F E :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  -- Conjugate `S` onto the split diagonal torus.
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy F _ hG).1 B.S (Gm (Spec (CommRingCat.of F)))
    B.i (HermitianRoot.SchemeModel.cocharacter F E H w hw) hi
    (HermitianRoot.SchemeModel.isMaximalSplitTorus_cocharacter F E H w hw)
  set b := HermitianRoot.SchemeModel.conjRoot e with hbdef
  -- The character lattice of `S` is `ℤ b`.
  let σ : B.S ≅ Gm (Spec (CommRingCat.of F)) :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let c := characterLattice.congr σ
  have ha : c.symm (𝟙 (Gm (Spec (CommRingCat.of F)))) = -b := by
    change σ.hom ≫ 𝟙 _ = -(-(Additive.ofMul e.hom : rationalCharacters B.S.toGrp))
    rw [Category.comp_id, neg_neg]
  have hrank : ∀ χ : characterLattice B.S, ∃ m : ℤ, χ = m • b := by
    intro χ
    obtain ⟨m, hm⟩ : ∃ m : ℤ, c χ = m • 𝟙 (Gm (Spec (CommRingCat.of F))) :=
      ⟨_, eq_gmEndEquiv_zsmul F (c χ)⟩
    refine ⟨-m, ?_⟩
    calc χ = c.symm (c χ) := (c.symm_apply_apply χ).symm
      _ = -m • b := by
        rw [hm, ← AddEquiv.coe_toAddMonoidHom, map_zsmul, AddEquiv.coe_toAddMonoidHom, ha,
          smul_neg, neg_smul]
  -- The norm-order formula.
  set v := FML.normalizedMultiplicativeValuation F with hvdef
  have hα := HermitianRoot.SchemeModel.characterRestrict_conjCharacter Z g e he
  refine ⟨HermitianRoot.SchemeModel.conjCharacterEquiv Z g e he, ?_⟩
  rw [(E₀.minimalLeviZeroComparison).1 (HermitianRoot.SchemeModel.isSimplyConnected F E H w hw),
    ← IntegerValuation.characterValuationKernel_normalized F Z.Z]
  ext z
  rw [Subgroup.mem_comap, mem_normIntegerUnits_iff]
  have hord := IntegerValuation.order_norm_rationalCharacterEval v Z.s Z.bijective hα z
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F E, order_normalized_eq_normalizedUnitOrder,
    ← HermitianRoot.SchemeModel.conjCharacterEquiv_apply Z g e he] at hord
  constructor
  · intro hz
    have h1 : IntegerValuation.centralizerValuation v Z.s Z.bijective z = 1 := by
      rw [← MonoidHom.mem_ker, IntegerValuation.centralizerValuation_ker]
      exact hz
    rw [h1, toAdd_one, map_zero, mul_zero] at hord
    exact_mod_cast hord
  · intro hz
    have hz' : normalizedUnitOrder F (.ofMul (Units.map (Algebra.norm F)
        (HermitianRoot.SchemeModel.conjCharacterEquiv Z g e he z))) = 0 := hz
    rw [hz', Int.cast_zero] at hord
    have h0 : RealTorusSpace.eval B.S b
        (IntegerValuation.centralizerValuation v Z.s Z.bijective z).toAdd = 0 := by
      have h2 : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.1 hord.symm).resolve_left h2
    rw [mem_characterValuationKernel]
    intro χ
    have hspec := IntegerValuation.centralizerValuation_spec v Z.s Z.bijective z χ
    obtain ⟨m, hm⟩ := hrank (BruhatTits.Cartan.characterRestriction Z.s χ)
    rw [hm, RealTorusSpace.eval_eq_pair, TensorProduct.tmul_smul, map_zsmul,
      LinearMap.smul_apply, ← RealTorusSpace.eval_eq_pair, h0, smul_zero] at hspec
    have h3 : (IntegerValuation.orderUnits v (rationalCharacterEval χ z)).toAdd = 0 := by
      have h4 : ((IntegerValuation.orderUnits v (rationalCharacterEval χ z)).toAdd : ℝ) = 0 :=
        hspec.symm
      exact_mod_cast h4
    exact (IntegerValuation.orderUnits_eq_one_iff v _).1 (toAdd_eq_zero.1 h3)

end LocalField

end Langlands.Geometry.Building
