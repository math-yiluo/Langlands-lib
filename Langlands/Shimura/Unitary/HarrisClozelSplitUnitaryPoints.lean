import Langlands.Shimura.Unitary.HarrisUnitaryWeilRestriction
import Langlands.Shimura.Unitary.DivisionAdelicInvolutionLocal
import Langlands.Shimura.Unitary.SplitPlaceConjugatePair
import Langlands.Shimura.Unitary.HarrisDivisionLevels
import Langlands.TraceFormula.DivisionLocalChartTopology
import Langlands.TraceFormula.TwistedOrbital
import Langlands.JacquetLanglands.DivisionUnitCompactQuotient

/-! # The unitary local group at a split place of the CM extension -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n) [FiniteDimensional F A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Gp[" w "]" => PlaceGroupPoints F Gd (.inr w)

omit [NumberField E] in
/-- The arithmetic and semilinear constructions give the same conjugate finite place. -/
theorem conjFinitePlace_eq_harris (w : Langlands.Global.FinitePlace F) :
    conjFinitePlace E w = Harris.conjPlace F w := rfl

variable (v : Langlands.Global.FinitePlace E)

local notation "Ev" => v.adicCompletion E
local notation "B" => Ev ⊗[E] A
local notation "σv" => D.involution.baseChange Ev
local notation "Wv" => FinitePlacesAbove F v

/-- The unit coordinates in all local division factors above the base place. -/
def divisionFactorPoints : Bˣ ≃* ∀ w : Wv, Gp[w.1] :=
  (PlaceTensor.placeUnitsEquiv v A).trans
    (MulEquiv.piCongrRight fun w =>
      (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
        (CommAlgCat.of F (w.1.adicCompletion F))).symm)

omit [FiniteDimensional F A] in
private theorem placeTensor_involution (w : Langlands.Global.FinitePlace F)
    (hw : w.asIdeal.LiesOver v.asIdeal) (hw' : (conjFinitePlace E w).asIdeal.LiesOver v.asIdeal)
    (x : B) :
    PlaceTensor.placeTensorEquiv v A (σv x) ⟨w, hw⟩ =
      (semilinearInvolution D).tensorMap
        (finiteCompletionEquiv (cmConjugation E F).toRingEquiv w).toRingHom
        (isConjCompatible_finiteCompletionEquiv D w)
        (PlaceTensor.placeTensorEquiv v A x ⟨conjFinitePlace E w, hw'⟩) := by
  have : w.asIdeal.LiesOver v.asIdeal := hw
  have : (Harris.conjPlace F w).asIdeal.LiesOver v.asIdeal := hw'
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul s a =>
      rw [AlgebraInvolution.baseChange_tmul, PlaceTensor.placeTensorEquiv_tmul,
        PlaceTensor.placeTensorEquiv_tmul, FiniteAlgebraUnits.SemilinearInvolution.tensorMap_tmul]
      have h := FiniteUnitary.conjCompletionEquiv_completionMap_of_liesOver v w s
      exact congrArg (fun t => t ⊗ₜ[F] D.involution a) h.symm

private theorem divisionFactorPoints_involution (w : Langlands.Global.FinitePlace F)
    (hw : w.asIdeal.LiesOver v.asIdeal) (hw' : (conjFinitePlace E w).asIdeal.LiesOver v.asIdeal)
    (x : Bˣ) :
    divisionFactorPoints (A := A) v ((σv).inverseUnits x) ⟨w, hw⟩ =
      divisionLocalInvolution D w (divisionFactorPoints (A := A) v x ⟨conjFinitePlace E w, hw'⟩) := by
  let e := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
    (CommAlgCat.of F (w.adicCompletion F))
  let e' := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A)
    (CommAlgCat.of F ((conjFinitePlace E w).adicCompletion F))
  apply e.injective
  change e (e.symm (PlaceTensor.placeUnitsEquiv v A ((σv).inverseUnits x) ⟨w, hw⟩)) =
    e (divisionLocalInvolution D w (e'.symm (PlaceTensor.placeUnitsEquiv v A x ⟨_, hw'⟩)))
  rw [MulEquiv.apply_symm_apply]
  have he := (semilinearInvolution D).affinePointsEquiv_pointsEquiv (Module.finBasis F A)
    (finiteCompletionEquiv (cmConjugation E F).toRingEquiv w)
    (isConjCompatible_finiteCompletionEquiv D w)
    (e'.symm (PlaceTensor.placeUnitsEquiv v A x ⟨_, hw'⟩))
  change _ = _ at he
  rw [MulEquiv.apply_symm_apply] at he
  refine Eq.trans ?_ he.symm
  apply Units.ext
  change PlaceTensor.placeTensorEquiv v A (σv (x⁻¹ : Bˣ).val) ⟨w, hw⟩ =
    (semilinearInvolution D).tensorMap _ _
      ((PlaceTensor.placeUnitsEquiv v A x ⟨conjFinitePlace E w, hw'⟩)⁻¹ :
        ((conjFinitePlace E w).adicCompletion F ⊗[F] A)ˣ).val
  rw [← Pi.inv_apply, ← map_inv]
  exact placeTensor_involution D v w hw hw' (x⁻¹ : Bˣ).val

/-- Evaluation at the two indices of a product indexed by a two-element type. -/
def pairEvaluation {I : Type*} {G : I → Type*} [∀ i, Group (G i)] (i j : I)
    (hij : i ≠ j) (hcover : ∀ k, k = i ∨ k = j) : (∀ k, G k) ≃* G i × G j := by
  classical
  refine MulEquiv.ofBijective
    (({ toFun := fun x => (x i, x j)
        map_one' := rfl
        map_mul' := fun _ _ => rfl } : (∀ k, G k) →* G i × G j)) ⟨?_, ?_⟩
  · intro x y h
    funext k
    rcases hcover k with rfl | rfl
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro ⟨x, y⟩
    exact ⟨Pi.mulSingle i x * Pi.mulSingle j y, by simp [hij, hij.symm]⟩

variable (w : Langlands.Global.FinitePlace F) [hw : w.asIdeal.LiesOver v.asIdeal]
  (hsplit : FiniteUnitary.IsSplitPlace E F v)

local notation "w'" => conjFinitePlace E w

omit [NumberField E] in
private theorem conj_liesOver : (w').asIdeal.LiesOver v.asIdeal :=
  FiniteUnitary.conjPlace_liesOver_of_liesOver v w

/-- The two conjugate division factors of the completed algebra at a split place. -/
def splitFactorPoints : Bˣ ≃* Gp[w] × Gp[w'] :=
  (divisionFactorPoints (A := A) v).trans
    (pairEvaluation (G := fun k : Wv => Gp[k.1]) ⟨w, hw⟩ ⟨w', conj_liesOver v w⟩
      (fun h => (FiniteUnitary.splitPlaceConjugatePair E F v hsplit w hw).1
        (congrArg Subtype.val h))
      (fun k => ((FiniteUnitary.splitPlaceConjugatePair E F v hsplit w hw).2.2 k.1 k.2).imp
        Subtype.ext Subtype.ext))

/-- The first coordinate of the inverse involution is read from the conjugate place. -/
theorem splitFactorPoints_involution_fst (x : Bˣ) :
    (splitFactorPoints (A := A) v w hsplit ((σv).inverseUnits x)).1 =
      divisionLocalInvolution D w (splitFactorPoints (A := A) v w hsplit x).2 :=
  divisionFactorPoints_involution D v w hw (conj_liesOver v w) x

/-- The second coordinate of the inverse involution is read from the chosen place. -/
theorem splitFactorPoints_involution_snd (x : Bˣ) :
    (splitFactorPoints (A := A) v w hsplit ((σv).inverseUnits x)).2 =
      (divisionLocalInvolution D w).symm (splitFactorPoints (A := A) v w hsplit x).1 := by
  apply (divisionLocalInvolution D w).injective
  rw [MulEquiv.apply_symm_apply, ← splitFactorPoints_involution_fst]
  congr 2
  change (σv).units (((σv).units (x⁻¹ : Bˣ))⁻¹) = x
  rw [← AlgebraInvolution.units_inv, inv_inv, AlgebraInvolution.units_units]

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]

/-- At a split place, projecting to the chosen completed factor identifies the local unitary
points with the actual division-group points at that factor. -/
def splitUnitaryLocalPointsEquiv :
    PlaceGroupPoints E D.totallyRealUnitaryGroupScheme (.inr v) ≃* Gp[w] := by
  let e := splitFactorPoints (A := A) v w hsplit
  let u := AlgebraInvolution.SchemeModel.unitaryAffinePointsEquiv D.totallyRealBasis D.involution
    (CommAlgCat.of E Ev)
  let f := (MonoidHom.fst Gp[w] Gp[w']).comp
    (e.toMonoidHom.comp ((σv).unitary.subtype.comp u.toMonoidHom))
  have he (x : (σv).unitary) : (e x.val).2 = (divisionLocalInvolution D w).symm (e x.val).1 := by
    have hx : (σv).inverseUnits x.val = x.val := x.property.symm
    have h := splitFactorPoints_involution_snd D v w hsplit x.val
    rw [hx] at h
    exact h
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hfirst : (e (u x).val).1 = (e (u y).val).1 := h
    apply u.injective
    apply Subtype.ext
    apply e.injective
    exact Prod.ext hfirst ((he (u x)).trans ((congrArg _ hfirst).trans (he (u y)).symm))
  · intro a
    let b := e.symm (a, (divisionLocalInvolution D w).symm a)
    have hb : b ∈ (σv).unitary := by
      change b = (σv).inverseUnits b
      apply e.injective
      have heq : e b = (a, (divisionLocalInvolution D w).symm a) := e.apply_symm_apply _
      refine Prod.ext ?_ ?_
      · rw [show (e ((σv).inverseUnits b)).1 = divisionLocalInvolution D w (e b).2 from
          splitFactorPoints_involution_fst D v w hsplit b, heq, MulEquiv.apply_symm_apply]
      · rw [show (e ((σv).inverseUnits b)).2 = (divisionLocalInvolution D w).symm (e b).1 from
          splitFactorPoints_involution_snd D v w hsplit b, heq]
    refine ⟨u.symm ⟨b, hb⟩, ?_⟩
    change (e (u (u.symm ⟨b, hb⟩)).val).1 = a
    rw [MulEquiv.apply_symm_apply, e.apply_symm_apply]

end Langlands.Shimura.HarrisClozel

namespace Langlands.Shimura.HarrisClozel

open _root_.Topology Langlands.QuotientIntegration Langlands.TraceFormula

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  (w : Langlands.Global.FinitePlace F)

local notation "Hd" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)

/-- Every ordinary orbit in the actual local point group at a division place is a closed
embedding of its centralizer quotient. -/
theorem isClosedEmbedding_ordinaryOrbit_divisionPlace (hdiv : IsDivisionAt A w) (a : Hd) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id Hd) a id) := by
  let P := FiniteCompletion F w
  let B := P ⊗[F] A
  let : ValuativeRel P := FiniteCompletion.valuativeRel w
  let : IsNonarchimedeanLocalField P := FiniteCompletion.isNonarchimedeanLocalField w
  let : DivisionRing B := placeDivisionRing A w hdiv
  let : TopologicalSpace B := moduleTopology P B
  let : IsModuleTopology P B := ⟨rfl⟩
  let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing P B
  let : IsTopologicalGroup Bˣ := JacquetLanglands.units_isTopologicalGroup P B
  let e : Hd ≃ₜ* Bˣ := finiteAlgebraLocalChartContinuousEquiv F A w (AlgEquiv.refl : B ≃ₐ[P] B)
  let C := twistedCentralizer (MonoidHom.id Hd) a
  let C' := twistedCentralizer (MonoidHom.id Bˣ) (e a)
  have hC' : Subgroup.center Bˣ ≤ C' := by
    change Subgroup.center Bˣ ≤ twistedCentralizer (MonoidHom.id Bˣ) (e a)
    rw [twistedCentralizer_id]
    exact Subgroup.center_le_centralizer _
  let : CompactSpace (LeftQuotient C') :=
    JacquetLanglands.compactSpace_leftQuotient_divisionUnits P B C' hC'
  let carrierEquiv : LeftQuotient C ≃ₜ LeftQuotient C' :=
    Homeomorph.Quotient.congr e.toHomeomorph (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ twistedCentralizer (MonoidHom.id Hd) a ↔
        e y * (e x)⁻¹ ∈ twistedCentralizer (MonoidHom.id Bˣ) (e a)
      rw [← map_inv, ← map_mul, twistedCentralizer_id, twistedCentralizer_id,
        Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff,
        ← map_mul, ← map_mul]
      exact e.injective.eq_iff.symm)
  let : CompactSpace (LeftQuotient C) := carrierEquiv.symm.compactSpace
  let hq := leftQuotient_isOpenQuotientMap C
  let orbit := twistedOrbitFunction (MonoidHom.id Hd) a id
  have hcont : Continuous orbit :=
    hq.isQuotientMap.continuous_iff.mpr ((continuous_inv.mul continuous_const).mul continuous_id)
  apply hcont.isClosedEmbedding
  intro q q' h
  obtain ⟨x, rfl⟩ := hq.surjective q
  obtain ⟨y, rfl⟩ := hq.surjective q'
  change twistedConj (MonoidHom.id Hd) x a = twistedConj (MonoidHom.id Hd) y a at h
  refine Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)
  change twistedConj (MonoidHom.id Hd) (y * x⁻¹) a = a
  rw [← twistedConj_mul, ← h, twistedConj_mul, mul_inv_cancel, twistedConj_one]

end Langlands.Shimura.HarrisClozel
