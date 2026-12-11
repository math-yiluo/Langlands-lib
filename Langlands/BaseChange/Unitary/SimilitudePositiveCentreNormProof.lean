import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.GroupScheme.AffineWeilCharacterNorm
import Langlands.GroupScheme.Quaternionic.OrthogonalMoritaWeightMultiplicity

/-! # The norm on the positive centre and the norm-one sections -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory NumberField
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.BaseChange.Unitary

private theorem orderedNorm_eq_pow_of_fixed {X : Type} [Group X]
    (θ : X →* X) {x : X} (hx : θ x = x) (m : ℕ) :
    similitudeOrderedNorm θ m x = x ^ m := by
  have hit (r : ℕ) : (θ^[r]) x = x := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', ih, hx]
  induction m with
  | zero => simp [similitudeOrderedNorm]
  | succ m ih =>
    unfold similitudeOrderedNorm at ih ⊢
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, hit, pow_succ]

private theorem map_orderedNorm {X Y : Type} [Group X] [Group Y]
    (θ : X →* X) (ψ : Y →* Y) (f : X →* Y) (h : ∀ x, f (θ x) = ψ (f x))
    (m : ℕ) (x : X) :
    f (similitudeOrderedNorm θ m x) = similitudeOrderedNorm ψ m (f x) := by
  have hit (r : ℕ) : f ((θ^[r]) x) = (ψ^[r]) (f x) := by
    induction r with
    | zero => rfl
    | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]
  simp only [similitudeOrderedNorm, map_list_prod, List.map_map, Function.comp_def, hit]

private theorem characterUnits_eq_of_stablyConjugate {k F : Type}
    [Field k] [NumberField k] [Field F] [Algebra k F]
    {H : GroupScheme (Spec (CommRingCat.of k))} (χ : AlgebraicCharacter k H)
    {u v : H.affinePoints (CommAlgCat.of k F)}
    (h : SimilitudeStablyConjugate (F := F) u v) :
    characterUnits k H χ (CommAlgCat.of k F) u =
      characterUnits k H χ (CommAlgCat.of k F) v := by
  obtain ⟨c, -, hc⟩ := h
  let e := CommAlgCat.ofHom ((Algebra.ofId F (AlgebraicClosure F)).restrictScalars k)
  let χgeom := characterUnits k H χ (CommAlgCat.of k (AlgebraicClosure F))
  apply Units.map_injective (f := e.hom.toRingHom.toMonoidHom) e.hom.injective
  rw [← characterUnits_naturality, ← characterUnits_naturality]
  change χgeom (geometricPointMap H u) = χgeom (geometricPointMap H v)
  change c⁻¹ * geometricPointMap H u * c = geometricPointMap H v at hc
  rw [← hc, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]

private theorem characterNorm_weilUnit_normCharacter {k L : Type}
    [Field k] [NumberField k] [Field L] [Algebra k L] [FiniteDimensional k L]
    (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (χ : AlgebraicCharacter k G) (x : AdelicGroupPoints k G) :
    let H := AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
    let χL := (GroupScheme.baseChange (Spec.algebraMap k L)).map χ ≫
      (Gm.baseChangeIso (Spec.algebraMap k L)).hom
    characterNorm k H (AffineWeil.normCharacter k L (AffineWeil.unitBaseChange k L G) χL)
      (AdelicGroupPoints.map k G H (AffineWeil.unit k L G) x) =
        characterNorm k G χ x ^ Module.finrank k L := by
  dsimp only
  let A := CommAlgCat.of k (Adeles k)
  let H := AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
  let χL : AffineWeil.unitBaseChange k L G ⟶ (Gm (Spec (CommRingCat.of L))).toGrp :=
    (GroupScheme.baseChange (Spec.algebraMap k L)).map χ ≫
      (Gm.baseChangeIso (Spec.algebraMap k L)).hom
  have hu : characterUnits k H
      (AffineWeil.normCharacter k L (AffineWeil.unitBaseChange k L G) χL) A
      (G.affinePointsTarget (AffineWeil.unit k L G) A x) =
        characterUnits k G χ A x ^ Module.finrank k L := by
    change Gm.affineUnitsEquiv _ _
      (_ ≫ (AffineWeil.normCharacter k L (AffineWeil.unitBaseChange k L G) χL).hom.hom) = _
    rw [AffineWeil.normCharacter_affineUnits, AffineWeil.unit_affinePoints]
    rw [← Langlands.Algebra.tensorNormUnits_scalar (B := L) (characterUnits k G χ A x)]
    congr 1
    change Gm.affineUnitsEquiv (CommRingCat.of L) (CommAlgCat.of L (L ⊗[k] A))
      (affinePointsBaseChangeMulEquiv k L (L ⊗[k] A) G
          (G.affinePointMap (CommAlgCat.ofHom Algebra.TensorProduct.includeRight) x) ≫
        (((GroupScheme.baseChange (Spec.algebraMap k L)).map χ).hom.hom ≫
          (Gm.baseChangeIso (Spec.algebraMap k L)).hom.hom.hom)) = _
    rw [← Category.assoc, ← affinePointsBaseChangeMulEquiv_comp, Gm.affineUnitsEquiv_baseChange]
    exact characterUnits_naturality k G χ (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[k] L ⊗[k] A)) x
  change IdeleAbsoluteValue.full k
      (characterUnits k H (AffineWeil.normCharacter k L (AffineWeil.unitBaseChange k L G) χL) A
        (G.affinePointsTarget (AffineWeil.unit k L G) A x)) =
    (IdeleAbsoluteValue.full k (characterUnits k G χ A x)) ^ _
  rw [hu, map_pow]

private theorem eq_one_of_positiveRationalQuotient_compact {k : Type}
    [Field k] [NumberField k] {H : GroupScheme (Spec (CommRingCat.of k))}
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ H)
    [CompactSpace (PositiveRationalQuotient k H T i)]
    (φ : AdelicGroupPoints k H →ₜ* ℝ≥0ˣ)
    (hP : ∀ a : intrinsicSubgroup k T, φ (positivePointMap k H T i a) = 1)
    (hQ : ∀ q : RationalGroupPoints k H, φ (rational k H q) = 1)
    (y : AdelicGroupPoints k H) : φ y = 1 := by
  let Γ := positiveRationalSubgroup k H T i
  have hΓ : Γ ≤ φ.toMonoidHom.ker := by
    apply sup_le
    · rintro _ ⟨a, ha, rfl⟩
      exact hP ⟨a, ha⟩
    · rintro _ ⟨q, rfl⟩
      exact hQ q
  have hInv (a : Γ) (z : AdelicGroupPoints k H) : φ (a.val * z) = φ z := by
    rw [map_mul, show φ a.val = 1 from hΓ a.property, one_mul]
  let f := LeftCosetSpace.lift Γ φ hInv
  have hf : Continuous f := LeftCosetSpace.continuous_lift Γ _ _ φ.continuous
  have hRange : Set.range f = (φ.toMonoidHom.range : Set ℝ≥0ˣ) := by
    ext t
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨z, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨LeftCosetSpace.mk Γ z, rfl⟩
  have hCompact := hRange ▸ isCompact_range hf
  exact continuousMonoidHom_eq_one_on_compactSubgroup
    (ContinuousMonoidHom.id ℝ≥0ˣ) φ.toMonoidHom.range hCompact ⟨y, rfl⟩

section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator

private theorem positivePointMap_restricted (a : intrinsicSubgroup k T) :
    positivePointMap k H T iH a =
      AdelicGroupPoints.map k G H j (positivePointMap k G T iG a) := by
  rw [positivePointMap_apply, positivePointMap_apply, map_comp_apply]

private theorem adelicAut_positivePointMap (a : intrinsicSubgroup k T) :
    adelicAut k τ (positivePointMap k H T iH a) = positivePointMap k H T iH a := by
  let : IsGalois k L := D.cyclic.isGalois
  rw [positivePointMap_restricted D a, adelicAut_apply]
  exact (AffineWeil.mem_range_unit_iff_galois_fixed k L G _ _).mp
    ⟨positivePointMap k G T iG a, rfl⟩ D.generator

private theorem orderedNorm_positivePointMap (a : intrinsicSubgroup k T) :
    similitudeOrderedNorm (adelicAut k τ).toMonoidHom l (positivePointMap k H T iH a) =
      AdelicGroupPoints.map k G H j (positivePointMap k G T iG (a ^ l)) := by
  rw [orderedNorm_eq_pow_of_fixed _ (adelicAut_positivePointMap D a),
    ← map_pow (positivePointMap k H T iH), positivePointMap_restricted D]

private theorem characterNorm_adelicAut (χ : AlgebraicCharacter k H)
    (y : AdelicGroupPoints k H) :
    characterNorm k H χ (adelicAut k τ y) = characterNorm k H χ y := by
  let := D.compactExtension
  let u := characterNorm k H χ
  let v := u.comp (AdelicGroupPoints.map k H H (τ).asIso.hom)
  let φ : AdelicGroupPoints k H →ₜ* ℝ≥0ˣ :=
    ⟨v.toMonoidHom / u.toMonoidHom, v.continuous.div' u.continuous⟩
  have hP (a : intrinsicSubgroup k T) : φ (positivePointMap k H T iH a) = 1 := by
    change u (adelicAut k τ (positivePointMap k H T iH a)) /
      u (positivePointMap k H T iH a) = 1
    rw [adelicAut_positivePointMap, div_self']
  have hQ (q : RationalGroupPoints k H) : φ (rational k H q) = 1 := by
    change characterNorm k H χ (adelicAut k τ (rational k H q)) /
      characterNorm k H χ (rational k H q) = 1
    rw [adelicAut_apply, ← characterNorm_comp, characterNorm_rational,
      characterNorm_rational, div_one]
  exact div_eq_one.mp (eq_one_of_positiveRationalQuotient_compact T iH φ hP hQ y)

private theorem characterNorm_orderedNorm (χ : AlgebraicCharacter k H)
    (y : AdelicGroupPoints k H) :
    characterNorm k H χ (similitudeOrderedNorm (adelicAut k τ).toMonoidHom l y) =
      characterNorm k H χ y ^ l := by
  let u := characterNorm k H χ
  let θ := (adelicAut k τ).toMonoidHom
  exact (map_orderedNorm θ (MonoidHom.id _) u.toMonoidHom
    (characterNorm_adelicAut D χ) l y).trans
      (orderedNorm_eq_pow_of_fixed (MonoidHom.id _) rfl l)

private theorem characterNorm_eq_of_local_norms
    (x : AdelicGroupPoints k G) (y : AdelicGroupPoints k H)
    (hArch : ∀ v : NumberField.InfinitePlace k, IsSimilitudeStableNorm (k := k)
      (F := v.Completion) j τ l (atPlace k G (.inl v) x) (atPlace k H (.inl v) y))
    (hf : ∀ v : Langlands.Global.FinitePlace k, IsSimilitudeStableNorm (k := k)
      (F := FiniteCompletion k v) j τ l (atPlace k G (.inr v) x) (atPlace k H (.inr v) y))
    (χ : AlgebraicCharacter k H) :
    characterNorm k H χ (similitudeOrderedNorm (adelicAut k τ).toMonoidHom l y) =
      characterNorm k H χ (AdelicGroupPoints.map k G H j x) := by
  have he : AdelicGroupPoints.map k H (T).toGrp χ
      (similitudeOrderedNorm (adelicAut k τ).toMonoidHom l y) =
      AdelicGroupPoints.map k H (T).toGrp χ (AdelicGroupPoints.map k G H j x) := by
    apply ext_atPlace k (T).toGrp
    intro p
    simp only [atPlace_map]
    have hproj : atPlace k H p (similitudeOrderedNorm (adelicAut k τ).toMonoidHom l y) =
        similitudeOrderedNorm ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k p)) l
          (atPlace k H p y) :=
      map_orderedNorm (adelicAut k τ).toMonoidHom _ (atPlace k H p).toMonoidHom
        (fun z => atPlace_map k H (τ).asIso.hom p z) l y
    rw [hproj]
    apply (Gm.affineUnitsEquiv (CommRingCat.of k) (placeCompletion k p)).injective
    change characterUnits k H χ (placeCompletion k p) _ =
      characterUnits k H χ (placeCompletion k p) _
    cases p with
    | inl v => exact characterUnits_eq_of_stablyConjugate χ (hArch v)
    | inr v => exact characterUnits_eq_of_stablyConjugate χ (hf v)
  exact congrArg (fun z => IdeleAbsoluteValue.full k
    (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k (Adeles k)) z)) he

/-- Local stable norms and the diagonal Weil unit respect the adelic norm-one sections. -/
theorem similitudePositiveCentreNorm : SimilitudePositiveCentreNorm D := by
  refine ⟨orderedNorm_positivePointMap D, ?_⟩
  intro x y hArch hf
  rw [mem_normOneSubgroup, mem_normOneSubgroup]
  have hχ (χ : AlgebraicCharacter k H) :
      characterNorm k H χ y ^ l = characterNorm k H χ (AdelicGroupPoints.map k G H j x) := by
    rw [← characterNorm_orderedNorm D]
    exact characterNorm_eq_of_local_norms D x y hArch hf χ
  have hPower (u : ℝ≥0ˣ) (hu : u ^ l = 1) : u = 1 := by
    apply Units.ext
    exact (pow_eq_one_iff_of_nonneg (show (0 : ℝ≥0) ≤ u from zero_le) D.cyclic.pos.ne').mp
      (congrArg Units.val hu)
  constructor
  · intro hx χ
    apply hPower
    rw [hχ, ← characterNorm_comp]
    exact hx (j ≫ χ)
  · intro hy χ
    let χL := (GroupScheme.baseChange (Spec.algebraMap k L)).map χ ≫
      (Gm.baseChangeIso (Spec.algebraMap k L)).hom
    let χH := AffineWeil.normCharacter k L (extendedSimilitudeGroup D.basis s L) χL
    have h := hχ χH
    rw [hy χH, one_pow, characterNorm_weilUnit_normCharacter, D.cyclic.2.1] at h
    exact hPower _ h.symm

end Global

end Langlands.BaseChange.Unitary
