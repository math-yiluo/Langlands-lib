import Langlands.Covering.CentralCoverEisensteinFamilyRegularComparison
import Langlands.Covering.CentralCoverEisensteinCompactCutoffs
import Langlands.Covering.CentralCoverEisensteinCompactComparison
import Langlands.Covering.CentralCoverIntertwiningSmoothSlices
import Langlands.Covering.CentralCoverTorusFunctionalEquation
import Langlands.Global.AdelicEisensteinFamilyCompactChange

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace

universe u v w z

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  {A A' : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] {iV : V ⟶ Q} {l' : M' ⟶ Q}
  [IsClosedImmersion (iV ≫ q).hom.hom.left]
  {a' : A'.toGrp ⟶ M'} (r' : ParabolicRootPresentation q l' a')
  [Mono r'.data.i.hom.hom.left] [Fintype (relativeWeylGroup r'.data.i)]
  [Mono (CommGroupScheme.groupHom r'.data.f).hom.hom.left]
  (hA' : IsSplitTorus A'.toGrp) (hT' : IsSplitTorus r'.data.T.toGrp)
  (proj : Q ⟶ M') (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {K L : Subgroup (AdelicGroupPoints F G)} (hKP : IsIwasawaCompact p K) (hKQ : IsIwasawaCompact q K)
  (hLP : IsIwasawaCompact p L) (hLQ : IsIwasawaCompact q L)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  (jU : parabolicUnipotentImage F p iU →* E) (jV : parabolicUnipotentImage F q iV →* E)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- The finite-family regular comparison is invariant under a finite change of
maximal compact with fixed infinite projection. -/
def CoverEisensteinFamilyCompactChangeStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  have := hN
  have := hrho
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU → IsParabolicSubgroup q →
  LeviSubgroup.IsGeometricUnipotentRadical iV → IsIso (subgroupMultiplication l' iV) →
  IsWeylConjugation p l q l' n c →
  IsFiniteCentralCovering π → IsRationalLift π σ → IsUnipotentLift π σ _ jU → IsUnipotentLift π σ _ jV →
  IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F G L →
  K.map (infinite F G).toMonoidHom = L.map (infinite F G).toMonoidHom →
  CoverFamilyRegularComparison.{u, v, max w u, max z u} iU l r hA hT iV l' r' hA' hT' proj n c
    hLP hLQ π σ jU jV rho hsmooth hcalc →
  CoverFamilyRegularComparison.{u, v, w, z} iU l r hA hT iV l' r' hA' hT' proj n c
    hKP hKQ π σ jU jV rho hsmooth hcalc

set_option maxHeartbeats 8500000 in
theorem coverEisensteinFamilyCompactChange : CoverEisensteinFamilyCompactChangeStatement.{u, v, w, z}
    r hA hT r' hA' hT' proj n c hKP hKQ hLP hLQ (π := π) (σ := σ) jU jV rho hN hrho hsmooth hcalc := by
  intro hG hU hq hV hmul hw hπ hσ hjU hjV hKmax hLmax hinf hcmp
    Ix _ φ b Db hφ hb EP DP hEP hEPreg Jx _ ψ coeff Dc hψ hcoeff hMreg R
  classical
  choose SP cutP hcutP htwP using fun i => coverEisensteinFiniteCompactCutoffs F G P M U p iU l K L hKP hLP
    hKmax hLmax hinf E π σ jU hπ hσ hjU rho hsmooth hcalc (φ i) (hφ i)
  choose SQ cutQ hcutQ htwQ using fun i => coverEisensteinFiniteCompactCutoffs F G Q M' V q iV l' K L hKQ hLQ
    hKmax hLmax hinf E π σ jV hπ hσ hjV rho hsmooth hcalc (ψ i) (hψ i)
  let Ip := Σ i : Ix, SP i
  let Iq := Σ i : Jx, SQ i
  let φ' (i : Ip) := cutP i.1 i.2.val
  let ψ' (i : Iq) := cutQ i.1 i.2.val
  let wp := weylParameter l c proj
  let wP (a : RealCharacterDual F P) (lam : ComplexCharacterParameter F P) := Complex.exp (complexParameterPairing F P lam a)
  let wQ (a : RealCharacterDual F Q) (lam : ComplexCharacterParameter F Q) := Complex.exp (complexParameterPairing F Q lam a)
  let b' (i : Ip) (lam : ComplexCharacterParameter F P) := b i.1 lam * wP i.2.val lam
  let coeff' (i : Iq) (lam : ComplexCharacterParameter F P) := coeff i.1 lam * wQ i.2.val (wp lam)
  have hφ' (i : Ip) := hcutP i.1 i.2.val i.2.property
  have hψ' (i : Iq) := hcutQ i.1 i.2.val i.2.property
  have hb' (i : Ip) : IsMeromorphicInCoordinatesOn (b' i) Db :=
    (hb i.1).mul_exp (complexParameterPairingAt i.2.val)
  have hcoeff' (i : Iq) : IsMeromorphicInCoordinatesOn (coeff' i) Dc :=
    (hcoeff i.1).mul_exp ((complexParameterPairingAt i.2.val).comp wp)
  choose Rp hp using fun i : Ip => exists_regular_summable_parameterTwist r hA hT hG hU hπ hσ hjU hLP rho
    (hφ' i).1 (hφ' i).2.2.2.2
  choose Rm hm using fun i : Ip => coverIntertwiningSmoothSlices F G P M U Q M' V A p iU l a r hA hT q iV l'
    proj n c hG hU hq hV hmul hw E π σ jU jV hπ hσ hjU hjV L hLP hLQ rho hN hrho hsmooth hcalc
    (φ' i) hLmax (hφ' i)
  choose Rq hRᵩ using fun i : Iq => exists_regular_summable_parameterTwist r' hA' hT' hG hV hπ hσ hjV hLQ rho
    (hψ' i).1 (hψ' i).2.2.2.2
  let Tp := ∑ i : Ip, max (max (Rp i) (Rm i)) 0
  let Tq := ∑ i : Iq, max (Rq i) 0
  have hpBound (i : Ip) : max (Rp i) (Rm i) ≤ Tp := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (max (Rp i) (Rm i)) 0)
      (fun i _ => le_max_right (max (Rp i) (Rm i)) 0) (Finset.mem_univ i))
  have hqBound (i : Iq) : Rq i ≤ Tq := (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (Rq i) 0) (fun i _ => le_max_right (Rq i) 0) (Finset.mem_univ i))
  obtain ⟨R₁, hR₁⟩ := hEPreg
  have hEPreg' : ∃ T : ℝ, ∀ lam, r.IsRegularParameter hA hT T lam → ∀ g,
      EP lam g = ∑ i, b' i lam * eisensteinSeries hLP π σ (φ' i) lam g := by
    refine ⟨max R₁ Tp, fun lam hlam g => ?_⟩
    rw [hR₁ lam (fun α hα => (le_max_left R₁ Tp).trans_lt (hlam α hα)) g, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coverEisensteinSeries_eq_finset_sum_of_twist (SP i) (fun x => wP x lam) (φ i) (cutP i) lam hKP hLP
      (htwP i lam) g (fun x hx => hp ⟨i, ⟨x, hx⟩⟩ lam (fun α hα =>
        ((le_max_left _ _).trans ((hpBound ⟨i, ⟨x, hx⟩⟩).trans (le_max_right _ _))).trans_lt (hlam α hα)) g),
      Finset.mul_sum, ← Finset.sum_coe_sort (SP i)]
    exact Finset.sum_congr rfl fun x _ => by simp only [b', φ', mul_assoc]
  obtain ⟨R₂, hR₂⟩ := hMreg
  have hMreg' : ∃ T : ℝ, ∀ lam, r.IsRegularParameter hA hT T lam → ∀ g,
      ∑ i, b' i lam * intertwiningOperator hLP hLQ π σ iU l iV jV c proj n (φ' i) lam g =
        ∑ i, coeff' i lam * ψ' i g := by
    refine ⟨max R₂ Tp, fun lam hlam g => ?_⟩
    let mu := wp lam
    let lift := coverRepresentedRadicalLift iV jV
    let rawK (f : E → ℂ) := intertwiningIntegral hKP π σ iU (iV ≫ q) lift n f lam g
    let rawL (f : E → ℂ) := intertwiningIntegral hLP π σ iU (iV ≫ q) lift n f lam g
    have hUntwist {H : Subgroup (AdelicGroupPoints F G)} (hQH : IsIwasawaCompact q H) (hPH : IsIwasawaCompact p H)
        (f : E → ℂ) : intertwiningOperator hPH hQH π σ iU l iV jV c proj n f lam g * hQH.heightPower mu (π g) =
          intertwiningIntegral hPH π σ iU (iV ≫ q) lift n f lam g := by
      change (hQH.heightPower (-mu) (π g) * _) * hQH.heightPower mu (π g) = _
      rw [mul_comm (hQH.heightPower (-mu) (π g)), mul_assoc, hQH.heightPower_neg_mul, mul_one]
      rfl
    have hraw (i : Ix) : rawK (φ i) = ∑ x ∈ SP i, wP x lam * rawL (cutP i x) :=
      coverIntertwiningIntegral_eq_finset_sum_of_twist (SP i) (fun x => wP x lam) (φ i) (cutP i) lam hKP hLP
        (htwP i lam) iU (iV ≫ q) lift n g (fun x hx => (hm ⟨i, ⟨x, hx⟩⟩ lam (fun α hα =>
          ((le_max_right _ _).trans ((hpBound ⟨i, ⟨x, hx⟩⟩).trans (le_max_right _ _))).trans_lt (hlam α hα))).1 g)
    have hne : hLQ.heightPower mu (π g) ≠ 0 := Complex.exp_ne_zero _
    apply mul_right_cancel₀ hne
    calc
      (∑ i, b' i lam * intertwiningOperator hLP hLQ π σ iU l iV jV c proj n (φ' i) lam g) * hLQ.heightPower mu (π g)
          = ∑ i, b i lam * rawK (φ i) := by
        simp only [Finset.sum_mul, mul_assoc, hUntwist]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hraw i, Finset.mul_sum, ← Finset.sum_coe_sort (SP i)]
        exact Finset.sum_congr rfl fun x _ => by simp only [b', φ', rawL, mul_assoc]
      _ = (∑ i, b i lam * intertwiningOperator hKP hKQ π σ iU l iV jV c proj n (φ i) lam g) * hKQ.heightPower mu (π g) := by
        simp only [Finset.sum_mul, mul_assoc, hUntwist, rawK]
      _ = (∑ i, coeff i lam * ψ i g) * hKQ.heightPower mu (π g) := by
        rw [hR₂ lam (fun α hα => (le_max_left R₂ Tp).trans_lt (hlam α hα)) g]
      _ = (∑ i, coeff' i lam * ψ' i g) * hLQ.heightPower mu (π g) := by
        simp only [Finset.sum_mul, mul_assoc]
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun i _ => ?_
        change coeff i lam * parameterTwist hKQ π (ψ i) mu g = _
        rw [htwQ i mu g, Finset.mul_sum, ← Finset.sum_coe_sort (SQ i)]
        exact Finset.sum_congr rfl fun x _ => by simp only [coeff', ψ', parameterTwist, mu, wQ, mul_assoc]
  obtain ⟨m, e, O, hO, hne, hEq⟩ := hcmp φ' b' Db hφ' hb' EP DP hEP hEPreg' ψ' coeff' Dc hψ'
    hcoeff' hMreg' (max R Tq)
  refine ⟨m, e, O, hO, hne, fun x hx => ⟨fun α hα => (le_max_left R Tq).trans_lt ((hEq x hx).1 α hα), ?_⟩⟩
  intro g
  let mu := wp (e x)
  rw [(hEq x hx).2 g, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coverEisensteinSeries_eq_finset_sum_of_twist (SQ i) (fun y => wQ y mu) (ψ i) (cutQ i) mu hKQ hLQ
    (htwQ i mu) g (fun y hy => hRᵩ ⟨i, ⟨y, hy⟩⟩ mu (fun α hα =>
      ((hqBound ⟨i, ⟨y, hy⟩⟩).trans (le_max_right _ _)).trans_lt ((hEq x hx).1 α hα)) g),
    Finset.mul_sum, ← Finset.sum_coe_sort (SQ i)]
  exact Finset.sum_congr rfl fun y _ => by simp only [coeff', ψ', mu, wp, mul_assoc]

end Langlands.Covering.CentralCover
