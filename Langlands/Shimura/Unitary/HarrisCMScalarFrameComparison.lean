import Langlands.Shimura.Unitary.ClozelCMScalarPoints
import Langlands.Shimura.Unitary.HarrisCMCentralFrameWeight
import Langlands.Global.AdelicLocalInclusion

/-! # The common frame cocharacter as an imaginary quadratic scalar norm -/

noncomputable section

open CategoryTheory NumberField IsDedekindDomain
open scoped NumberField TensorProduct CategoryTheory.MonObj
  Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzDual

open Langlands.Global.AdelicFunctoriality KottwitzUnramified

variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]

set_option quotPrecheck false

local notation "𝔭" => rationalPrimePlace p
local notation "Qp" => (𝔭).adicCompletion ℚ

private def quadraticLocalTensorEquiv :
    Qp ⊗[ℚ] L ≃+* (∀ u : FinitePlacesAbove L 𝔭, u.1.adicCompletion L) :=
  RingEquiv.ofBijective (finiteTensorMap 𝔭) ((completedTensorComparison ℚ L).1 𝔭)

open Classical in
/-- The unit in the tensor description of the local Weil restriction
supported at a single quadratic place. -/
def harrisScalarTensorAtPlace (u : FinitePlacesAbove L 𝔭) (x : (u.1.adicCompletion L)ˣ) :
    (Qp ⊗[ℚ] L)ˣ :=
  Units.map (quadraticLocalTensorEquiv (L := L) (p := p)).symm.toMonoidHom
    (MulEquiv.piUnits.symm (Pi.mulSingle u x))

open Classical in
theorem finiteTensorMap_harrisScalarTensorAtPlace (u : FinitePlacesAbove L 𝔭)
    (x : (u.1.adicCompletion L)ˣ) (v : FinitePlacesAbove L 𝔭) :
    finiteTensorMap 𝔭 (harrisScalarTensorAtPlace u x).val v =
      ((Pi.mulSingle (M := fun q : FinitePlacesAbove L 𝔭 => (q.1.adicCompletion L)ˣ) u x v :
        (v.1.adicCompletion L)ˣ) : v.1.adicCompletion L) :=
  congrFun ((quadraticLocalTensorEquiv (L := L) (p := p)).apply_symm_apply _) v

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [IsCMField L] [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L F) τ₀))
  (θ : ℂ →+* PadicAlgCl p)

local notation "Φ" => harrisCMSection E (algebraMap L F) τ₀
local notation "hΦ" => isCMSection_harrisCMSection E (algebraMap L F) τ₀
local notation "σ" => D.toSecondKindInvolution

/-- In every chart the point of the norm of the common right-frame
cocharacter is the scalar obtained from the inverse local norm of the
rational prime unit at the distinguished CM place. -/
theorem cocharPoint_eq_harrisCMScalarNorm (c : UnramifiedChart σ 𝔭 n)
    (hunr : IsUnramifiedAt 𝔭 F) (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (m : localCocharacters E F 𝔭 n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ C.hodgeFunction)
        (harrisCMCentralWeight (E →+* ℝ) n)) :
    let φ₀ := Φ C.distinguished
    let w := harrisPlace p θ φ₀
    let u := harrisPlace p θ (φ₀.comp (algebraMap L F))
    letI : w.1.asIdeal.LiesOver u.1.asIdeal := (harrisPlaceOverRestriction (L := L) θ φ₀).2
    (c.cocharPoint m : LocalPoints σ 𝔭) =
      D.clozelCMScalarSimilitudes L (CommAlgCat.of ℚ Qp)
        (harrisScalarTensorAtPlace u (FiniteExtension.localUnitNorm u.1 w.1 (primeUnit 𝔭 w))⁻¹) := by
  classical
  dsimp only
  let φ₀ := Φ C.distinguished
  let w := harrisPlace p θ φ₀
  let u := harrisPlace p θ (φ₀.comp (algebraMap L F))
  letI : w.1.asIdeal.LiesOver u.1.asIdeal := (harrisPlaceOverRestriction (L := L) θ φ₀).2
  let f := localDegree p θ C.hodgeFunction
  let d := inertiaDegree (harrisPlace p θ τ₀)
  let t : ℤ := -((f / d : ℕ) : ℤ)
  have hu : u = harrisPlace p θ τ₀ := by simp only [u, φ₀, harrisCMSection_comp]
  have hd : inertiaDegree u = d := congrArg inertiaDegree hu
  have hf : f = inertiaDegree w := localDegree_eq_inertiaDegree_harrisCM C θ hrank hunr
  have hx : (FiniteExtension.localUnitNorm u.1 w.1 (primeUnit 𝔭 w))⁻¹ = primeUnit 𝔭 u ^ t := by
    have h : FiniteExtension.localUnitNorm u.1 w.1 (primeUnit 𝔭 w) =
        primeUnit 𝔭 u ^ (inertiaDegree w / inertiaDegree u) :=
      localUnitNorm_primeUnit_harrisPlaceOverRestriction (L := L) θ φ₀ hunr
    rw [h, ← hf, hd]
    simp only [t, zpow_neg, zpow_natCast]
  rw [hx]
  have hs (v : FinitePlacesAbove L 𝔭) :
      Pi.mulSingle (M := fun q : FinitePlacesAbove L 𝔭 => (q.1.adicCompletion L)ˣ) u
        (primeUnit 𝔭 u ^ t) v = primeUnit 𝔭 v ^ (if v = u then t else 0) := by
    by_cases h : v = u
    · subst v
      rw [Pi.mulSingle_eq_same, if_pos rfl]
    · rw [Pi.mulSingle_eq_of_ne h, if_neg h, zpow_zero]
  have : IsSimpleRing A := D.simple
  have hinj : Function.Injective (algebraMap Qp (Qp ⊗[ℚ] A)) :=
    Algebra.TensorProduct.includeLeft_injective (S := Qp) (algebraMap ℚ A).injective
  apply (D.rationalInvolution.baseChange Qp).underlyingUnit_injective hinj
  apply Units.ext
  apply (chartEquiv c.charts).injective
  change (pointUnit c.charts (c.cocharPoint m).1 : MatrixProduct F 𝔭 n) =
    (pointUnit c.charts (D.clozelCMScalarSimilitudes L (CommAlgCat.of ℚ Qp)
      (harrisScalarTensorAtPlace u (primeUnit 𝔭 u ^ t))) : MatrixProduct F 𝔭 n)
  funext w'
  obtain ⟨φ, rfl⟩ := harrisPlace_surjective p θ w'
  letI : (harrisPlace p θ φ).1.asIdeal.LiesOver
      (harrisPlace p θ (φ.comp (algebraMap L F))).1.asIdeal :=
    (harrisPlaceOverRestriction (L := L) θ φ).2
  rw [c.pointUnit_cocharPoint, cocharMatrixUnit_val, D.pointUnit_clozelCMScalarSimilitudes L θ,
    finiteTensorMap_harrisScalarTensorAtPlace, hs, Matrix.algebraMap_eq_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  rw [exponents_eq_harrisCMScalar_norm C θ hunr hrank m hm φ j, ← hu]
  have hp : FiniteExtension.completionMap (harrisPlace p θ (φ.comp (algebraMap L F))).1
      (harrisPlace p θ φ).1 (primeUnit 𝔭 (harrisPlace p θ (φ.comp (algebraMap L F)))) =
        (primeUnit 𝔭 (harrisPlace p θ φ) : (harrisPlace p θ φ).1.adicCompletion F) :=
    map_natCast (FiniteExtension.completionMap _ _) (residuePrime 𝔭)
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, hp, t, f, d, hu]

section Adelic

open Langlands.Global AdelicGroupPoints

/-- The similitude points over the completion at a finite rational place are
the local similitudes of the base-changed involution. -/
def _root_.Langlands.Shimura.CentralSimpleUnitaryData.similitudePlacePointsEquiv
    (q : Langlands.Global.FinitePlace ℚ) :
    PlaceGroupPoints ℚ D.rationalGroupScheme (.inr q) ≃* LocalPoints σ q :=
  D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (FiniteCompletion ℚ q))

private theorem finiteIdeleProjection_inclusion_ne (v w : Langlands.Global.FinitePlace L) (h : v ≠ w)
    (x : (w.adicCompletion L)ˣ) :
    finiteIdeleProjection L v (finiteIdeleInclusion L w x) = 1 := by
  classical
  apply Units.ext
  exact Pi.mulSingle_eq_of_ne h x.val

/-- Insertion of a local quadratic scalar idele is insertion at the underlying
rational prime of the corresponding local scalar similitude point. -/
theorem clozelCMScalarIdeles_finiteInclusion
    (u : FinitePlacesAbove L 𝔭) (x : (u.1.adicCompletion L)ˣ) :
    D.clozelCMScalarIdeles L (finiteIdeleInclusion L u.1 x) =
      ofPlace ℚ D.rationalGroupScheme (.inr 𝔭)
        ((D.similitudePlacePointsEquiv 𝔭).symm
          (D.clozelCMScalarSimilitudes L (CommAlgCat.of ℚ Qp)
            (harrisScalarTensorAtPlace u x))) := by
  classical
  apply ext_atPlace ℚ D.rationalGroupScheme
  intro v
  cases v with
  | inl v =>
      rw [atPlace_ofPlace_of_ne ℚ D.rationalGroupScheme (.inr 𝔭) (.inl v) (by simp)]
      exact D.clozelCMScalarIdeles_atInfinite_eq_one L _ rfl v
  | inr v =>
      by_cases hv : v = 𝔭
      · subst v
        rw [atPlace_ofPlace_same]
        apply (D.similitudePlacePointsEquiv 𝔭).injective
        refine Eq.trans ?_ (MulEquiv.apply_symm_apply (D.similitudePlacePointsEquiv 𝔭) _).symm
        refine D.clozelCMScalarIdeles_atFinite L _ 𝔭 _ fun q => ?_
        rw [finiteTensorMap_harrisScalarTensorAtPlace]
        by_cases hq : q = u
        · subst q
          rw [Pi.mulSingle_eq_same, finiteIdeleProjection_inclusion]
        · rw [Pi.mulSingle_eq_of_ne hq, finiteIdeleProjection_inclusion_ne _ _
            (fun h => hq (Subtype.ext h))]
      · rw [atPlace_ofPlace_of_ne ℚ D.rationalGroupScheme (.inr 𝔭) (.inr v)
          (fun h => hv (Sum.inr.inj h))]
        apply (D.similitudePlacePointsEquiv v).injective
        rw [map_one]
        have h := D.clozelCMScalarIdeles_atFinite L (finiteIdeleInclusion L u.1 x) v 1
          (fun q => by
            have hq : q.1 ≠ u.1 := by
              intro he
              letI : q.1.asIdeal.LiesOver v.asIdeal := q.2
              letI : u.1.asIdeal.LiesOver (𝔭).asIdeal := u.2
              have hleft := Ideal.LiesOver.over (p := v.asIdeal) (P := q.1.asIdeal)
              have hright := Ideal.LiesOver.over (p := (𝔭).asIdeal) (P := u.1.asIdeal)
              rw [he] at hleft
              exact hv (HeightOneSpectrum.ext (hleft.trans hright.symm))
            rw [finiteIdeleProjection_inclusion_ne _ _ hq]
            simp)
        rw [map_one] at h
        exact h

/-- The common cocharacter point, inserted at the rational prime, is the
adelic scalar inclusion of the inverse local norm from the distinguished CM place. -/
theorem ofPlace_cocharPoint_eq_clozelCMScalarIdeles (c : UnramifiedChart σ 𝔭 n)
    (hunr : IsUnramifiedAt 𝔭 F) (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (m : localCocharacters E F 𝔭 n)
    (hm : embeddingCochar θ Φ m =
      normCochar n (frobeniusCMPerm hΦ θ) (localDegree p θ C.hodgeFunction)
        (harrisCMCentralWeight (E →+* ℝ) n)) :
    let φ₀ := Φ C.distinguished
    let w := harrisPlace p θ φ₀
    let u := harrisPlace p θ (φ₀.comp (algebraMap L F))
    letI : w.1.asIdeal.LiesOver u.1.asIdeal := (harrisPlaceOverRestriction (L := L) θ φ₀).2
    ofPlace ℚ D.rationalGroupScheme (.inr 𝔭)
        ((D.similitudePlacePointsEquiv 𝔭).symm (c.cocharPoint m : LocalPoints σ 𝔭)) =
      D.clozelCMScalarIdeles L (finiteIdeleInclusion L u.1
        (FiniteExtension.localUnitNorm u.1 w.1 (primeUnit 𝔭 w))⁻¹) := by
  dsimp only
  rw [clozelCMScalarIdeles_finiteInclusion]
  exact congrArg (fun z => ofPlace ℚ D.rationalGroupScheme (.inr 𝔭)
    ((D.similitudePlacePointsEquiv 𝔭).symm z))
    (cocharPoint_eq_harrisCMScalarNorm D C θ c hunr hrank m hm)

end Adelic

end Langlands.Shimura.KottwitzDual
