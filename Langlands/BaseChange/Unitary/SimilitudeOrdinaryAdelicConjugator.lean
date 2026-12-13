import Langlands.Algebra.AdelicConjugacySplitChart
import Langlands.Algebra.SplitChartRegularity
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryStableConjugator
import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.Shimura.Unitary.HarrisClozelSignPlaceComplement

/-! # Gram conjugators for ordinary adelic stable classes -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k M L B K P : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [Field P] [Algebra k K] [Algebra k P] [Algebra K P] [Algebra M P]
  [IsScalarTower k K P] [IsScalarTower k M P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "t" => (s).baseChange (Adeles k)
local notation "eA" => affinePointsEquiv D.basis s (CommAlgCat.of k (Adeles k))
local notation "g₀[" g "]" =>
  (s).basePointsEquiv.symm (affinePointsEquiv D.basis s (CommAlgCat.of k k) g)

/-- The principal map is the diagonal map in the algebra model. -/
theorem affinePointsEquiv_principal (g : RationalGroupPoints k G) :
    eA (rational k G g) = (s).diagonalPoints (Adeles k) g₀[g] := by
  let f := CommAlgCat.ofHom (Algebra.ofId k (Adeles k))
  change eA ((G).affinePointMap f g) = _
  refine (affinePointsEquiv_naturality D.basis s f g).trans ?_
  have hg := (s).basePointsEquiv.apply_symm_apply (affinePointsEquiv D.basis s (CommAlgCat.of k k) g)
  exact (congrArg ((s).pointsMap f.hom) hg.symm).trans ((s).pointsMap_diagonalPoints f.hom g₀[g])

private theorem ordinaryCoordinates_atPlace
    {g : RationalGroupPoints k G} {x : AdelicGroupPoints k G}
    (hx : IsSimilitudeAdelicStableClass g x) (v : Place k) :
    let f := adeleProjection k v
    let e := (AlgebraInvolution.changeCoefficients (A := B) f).toMonoidHom
    Units.map f.toMonoidHom ((t).multiplier (eA (rational k G g))) =
      Units.map f.toMonoidHom ((t).multiplier (eA x)) ∧
    IsConj (Units.map e ((t).underlyingUnit (eA (rational k G g))))
      (Units.map e ((t).underlyingUnit (eA x))) := by
  have hmap (y : AdelicGroupPoints k G) :
      affinePointsEquiv D.basis s (placeCompletion k v) (atPlace k G v y) =
        (s).pointsMap (adeleProjection k v) (eA y) :=
    affinePointsEquiv_naturality D.basis s (CommAlgCat.ofHom (adeleProjection k v)) y
  cases v with
  | inl v =>
    let : Infinite v.Completion := Infinite.of_injective _ (algebraMap k v.Completion).injective
    have hmap' (y : AdelicGroupPoints k G) :
        affinePointsEquiv D.basis s (CommAlgCat.of k v.Completion) (atPlace k G (.inl v) y) =
          (s).pointsMap (adeleProjection k (.inl v)) (eA y) := hmap y
    have h := ordinaryCoordinates_of_stablyConjugate D.basis s (hx.1 v)
    rw [hmap', hmap'] at h
    exact h
  | inr v =>
    have hmap' (y : AdelicGroupPoints k G) :
        affinePointsEquiv D.basis s (CommAlgCat.of k (FiniteCompletion k v)) (atPlace k G (.inr v) y) =
          (s).pointsMap (adeleProjection k (.inr v)) (eA y) := hmap y
    have h := ordinaryCoordinates_of_stablyConjugate D.basis s (hx.2 v)
    rw [hmap', hmap'] at h
    exact h

omit [IsScalarTower k K P] [IsScalarTower k M P] in
private theorem separable_ordinary_chart
    {g : RationalGroupPoints k G} (C : SimilitudeRegularCentralizerFields D K P g)
    [FiniteDimensional M B] [Algebra.IsCentral M B] [IsSimpleRing B] :
    (finiteGaloisSplittingChart M B (1 ⊗ₜ[M] ((s).underlyingUnit g₀[g] : B))).charpoly.Separable := by
  let a := (s).underlyingUnit g₀[g]
  let Q := (s).similitudeCentralizerAlgebra g₀[g]
  let i : P →ₐ[M] B :=
    { ((Subalgebra.val Q).comp C.centralizer.toAlgHom).toRingHom with
      commutes' := C.centralizerCM }
  let aQ : Q := ⟨a.val, ((s).mem_similitudeCentralizerAlgebra_iff g₀[g] a.val).mpr (Commute.refl _)⟩
  let p := C.centralizer.symm aQ
  have hp : i p = a.val := congrArg Subtype.val (C.centralizer.apply_symm_apply aQ)
  let : FiniteDimensional M P := FiniteDimensional.of_injective i.toLinearMap
    (fun _ _ h => C.centralizer.injective (Subtype.ext h))
  apply separable_charpoly_of_splittingChart _ _ (minpoly M p)
  · exact Algebra.IsSeparable.isSeparable M p
  · change Polynomial.aeval a.val (minpoly M p) = 0
    rw [← hp, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  · intro b c hb hc
    let bQ : Q := ⟨b, ((s).mem_similitudeCentralizerAlgebra_iff g₀[g] b).mpr hb⟩
    let cQ : Q := ⟨c, ((s).mem_similitudeCentralizerAlgebra_iff g₀[g] c).mpr hc⟩
    have hb' : i (C.centralizer.symm bQ) = b :=
      congrArg Subtype.val (C.centralizer.apply_symm_apply bQ)
    have hc' : i (C.centralizer.symm cQ) = c :=
      congrArg Subtype.val (C.centralizer.apply_symm_apply cQ)
    rw [← hb', ← hc']
    exact (Commute.all _ _).map i

omit [IsScalarTower k K P] [IsScalarTower k M P] in
/-- Every ordinary adelic point in the stable class of a rational point with a field
centralizer is obtained by the Gram construction on an adelic algebra unit. -/
theorem exists_adelicGramConjugator_of_stableClass
    {g : RationalGroupPoints k G} (C : SimilitudeRegularCentralizerFields D K P g)
    {x : AdelicGroupPoints k G} (hx : IsSimilitudeAdelicStableClass g x) :
    ∃ (w : (Adeles k ⊗[k] B)ˣ)
      (hw : Commute ((t).leftGram w) ((t).underlyingUnit ((s).diagonalPoints (Adeles k) g₀[g]))),
      (t).conjugateByWithGram ((s).diagonalPoints (Adeles k) g₀[g]) w hw = eA x := by
  let z := (t).underlyingUnit (eA x)
  let a := (s).underlyingUnit g₀[g]
  have hg := affinePointsEquiv_principal D g
  have hloc := ordinaryCoordinates_atPlace D hx
  have hmul : (t).multiplier (eA x) = (t).multiplier ((s).diagonalPoints (Adeles k) g₀[g]) := by
    rw [← hg]
    apply Units.ext
    apply Prod.ext
    · funext v
      exact (congrArg Units.val (hloc (.inl v)).1).symm
    · apply IsDedekindDomain.FiniteAdeleRing.ext
      intro v
      exact (congrArg Units.val (hloc (.inr v)).1).symm
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  let : Algebra.IsCentral M B := D.central
  let : IsSimpleRing B := D.simple
  let E := finiteGaloisSplittingField M B
  let : NumberField E := NumberField.of_module_finite M E
  let e := finiteGaloisSplittingChart M B
  let : Algebra k (Adeles M) := ((algebraMap M (Adeles M)).comp (algebraMap k M)).toAlgebra
  let : IsScalarTower k M (Adeles M) := IsScalarTower.of_algebraMap_eq' rfl
  let j := HarrisClozel.divisionTensorAdelesEquiv k M B
  let J := Units.mapEquiv j.toRingEquiv.toMulEquiv
  have hj : J ((t).underlyingUnit (eA (rational k G g))) = extendUnit (Adeles M) a := by
    rw [hg]
    apply Units.ext
    change j ((1 : Adeles k) ⊗ₜ[k] a.val) = (1 : Adeles M) ⊗ₜ[M] a.val
    rw [HarrisClozel.divisionTensorAdelesEquiv_tmul, map_one]
  have hconj : IsConj (extendUnit (Adeles M) a) (J z) := by
    apply isConj_adelic_of_local_isConj e a (J z) (separable_ordinary_chart D C)
    intro p
    let q := restrictPlace k M p
    let v := HarrisClozel.divisionPlaceTensorMap (E := k) (A := B) p
    have hproj (u : (Adeles k ⊗[k] B)ˣ) :
        Units.map (AlgebraInvolution.changeCoefficients (A := B)
          (adeleProjection M p)).toMonoidHom (J u) =
        Units.map v.toMonoidHom
          (Units.map (AlgebraInvolution.changeCoefficients (A := B)
            (adeleProjection k q)).toMonoidHom u) :=
      Units.ext (HarrisClozel.divisionTensorAdelesEquiv_place p u.val)
    rw [← hj, hproj, hproj]
    exact (Units.map v.toMonoidHom).map_isConj (hloc q).2
  rw [← hj] at hconj
  obtain ⟨w, hw⟩ := isConj_iff.mp (J.symm.toMonoidHom.map_isConj hconj)
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply, hg] at hw
  exact ⟨w⁻¹, SimilitudeTorus.exists_gram_conjugate t (by simpa only [inv_inv] using hw) hmul⟩

end Langlands.BaseChange.Unitary
