import Langlands.Global.AdelicEisensteinCenterMonicEquation
import Langlands.Global.AdelicEisensteinHolomorphicGrowthLift
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction

/-! # The central equation on the holomorphy domain of the Eisenstein series -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints InfiniteAdelicGroupPoints
  Langlands.Analysis.Meromorphic UniformGrowthFrechetSpace

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "H" => AdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "A∞" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "Act" => plotSmoothEnvelopingAction F G hsmooth hcalc

open Classical in
/-- Evaluation of an actual right differential at a point in a smooth infinite slice. The value
zero on a nonsmooth slice makes this a total scalar function of the input. -/
def smoothSliceDifferentialValue (u : A∞) (f : H → ℂ) (b : Gf) (x : G∞) : ℂ :=
  if hb : functionInfiniteSlice F G f b ∈ S then
    (Act u ⟨functionInfiniteSlice F G f b, hb⟩).val x
  else 0

theorem smoothSliceDifferentialValue_of_mem (u : A∞) (f : H → ℂ) (b : Gf) (x : G∞)
    (hb : functionInfiniteSlice F G f b ∈ S) :
    smoothSliceDifferentialValue hsmooth hcalc u f b x =
      (Act u ⟨functionInfiniteSlice F G f b, hb⟩).val x := by
  rw [smoothSliceDifferentialValue, dite_eq_left hb]

private theorem differentialEvaluation_eq_slice {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hN : 0 < N) (hρ : IsClosedSubgroup rho) (R : ℝ) (L : Subgroup Gf)
    (u : A∞) (b : Gf) (x : G∞) (w : UniformGrowthFrechetSpace F G rho hsmooth hcalc hN hρ R L) :
    differentialEvaluation F G rho hsmooth hcalc hN hρ R L u (pair F G x b) w =
      smoothSliceDifferentialValue hsmooth hcalc u (toFun F G rho hsmooth hcalc hN hρ R L w) b x := by
  let f : FinitePlotSmoothRationalFunctions F G :=
    (w : uniformGrowthLevelSubmodule F G rho hsmooth hcalc R L).val
  have hb : functionInfiniteSlice F G (toFun F G rho hsmooth hcalc hN hρ R L w) b ∈ S :=
    (finitePlotSmoothSlice F G b f).property
  rw [smoothSliceDifferentialValue_of_mem hsmooth hcalc u _ b x hb, differentialEvaluation_apply]
  change evaluate F G (finitePlotSmoothEnvelopingAction F G hsmooth hcalc u f).val (pair F G x b) = _
  rw [← finitePlotSmoothSlice_apply, finitePlotSmoothSlice_envelopingAction]
  rfl

section Continuation

variable {P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a) [Mono r.data.i.hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "Λ" => ComplexCharacterParameter F P

set_option maxHeartbeats 2500000 in
/-- The genuine differential evaluation of the continued series is meromorphic, with the same
holomorphy domain as the given pointwise continuation. -/
theorem eisensteinSmoothSliceDifferentialMeromorphic
    (hMero : EisensteinMeromorphicContinuationStatement.{0}) (hG : IsConnectedReductive G)
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (hKmax : IsMaximalCompactSubgroup F G K)
    (hN : 0 < N) (hρ : IsClosedSubgroup rho) {φ : H → ℂ}
    (hφ : IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F p iU l)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    {E : Λ → H → ℂ} {D : Set Λ} (hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D)
    (hReg : ∃ R₀ : ℝ, ∀ lam, r.IsRegularParameter hA hT R₀ lam → E lam = hK.eisensteinSeries φ lam)
    (u : A∞) (b : Gf) (x : G∞) :
    IsMeromorphicInCoordinatesOn (fun lam => smoothSliceDifferentialValue hsmooth hcalc u (E lam) b x) D := by
  refine ⟨(hE 1).1, fun m e => ?_⟩
  let f : (Fin m → ℂ) → ℂ := fun s => smoothSliceDifferentialValue hsmooth hcalc u (E (e s)) b x
  let V := e ⁻¹' D
  change IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) f V
  have hVo : IsOpen V := ((hE 1).2 m e).1
  have hVd : Dense V := ((hE 1).2 m e).2.1
  have hd : DifferentiableOn ℂ f V := by
    intro s hs
    obtain ⟨B, R, L, hB, hsB, _, _, w, hw, hwE⟩ :=
      eisensteinWeaklyHolomorphicGrowthLift iU r hA hT hK rho hsmooth hcalc hMero hG hU hKmax
        hN hρ φ hφ E D hE hReg e s hs
    let ev := differentialEvaluation F G rho hsmooth hcalc hN hρ R L u (pair F G x b)
    have hEq : EqOn f (fun t => ev (w t)) B := fun t ht => by
      change f t = ev (w t)
      rw [show ev (w t) = _ from differentialEvaluation_eq_slice hsmooth hcalc rho hN hρ R L u b x (w t),
        hwE t ht]
    exact (((hw ev).congr hEq).differentiableAt (hB.mem_nhds hsB)).differentiableWithinAt
  rw [isMeromorphicOn_iff]
  refine ⟨hVo, hVd, hd, fun s₀ => ?_⟩
  obtain ⟨W, hsW, R, L, _, w, Dw, hw, hwE⟩ :=
    exists_local_frechet_open_of_eisensteinContinuation r hA hT hK hMero hG hU rho hN hρ
      hsmooth hcalc hKmax hφ hE hReg e s₀
  have hLocal : HasLocalMeromorphicData (fun _ : Unit => f) s₀ := by
    refine hasLocalMeromorphicData_of_isMeromorphicOn hw
      (fun _ => differentialEvaluation F G rho hsmooth hcalc hN hρ R L u (pair F G x b))
      (fun t ht _ => ?_) hsW
    rw [differentialEvaluation_eq_slice, hwE t ht]
  obtain ⟨D₀, O, _, _, hOo, hOc, hsO, hOD, den, hDen, hNonzero, hNum⟩ := hLocal
  obtain ⟨num, hNum, hEq⟩ := hNum ()
  refine ⟨O, hOo, hOc, hsO, den, num, hDen, hNonzero, hNum, fun s hs => ?_⟩
  have hDense : V ∩ O ⊆ closure ((V ∩ O) ∩ D₀) := fun t ht =>
    (hVo.inter hOo).inter_closure ⟨ht, hOD ht.2⟩
  exact EqOn.of_subset_closure (fun t ht => hEq t ⟨ht.2, ht.1.2⟩)
    (((hDen.mono inter_subset_right).mul (hd.mono inter_subset_left)).continuousOn)
    ((hNum.mono inter_subset_right).continuousOn) inter_subset_left hDense hs

variable [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

/-- The same monic central differential equation holds in all smooth infinite slices of the
Eisenstein continuation on its pointwise holomorphy domain. -/
def ContinuedEisensteinCenterMonicEquationStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  EisensteinMeromorphicContinuationStatement.{0} → IsConnectedReductive G →
  LeviSubgroup.IsGeometricUnipotentRadical iU → IsIso (subgroupMultiplication l iU) →
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  ∀ (φ : H → ℂ), IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
  ∀ {e : ℕ} (hsM : SmoothOfRelativeDimension e M.X.hom),
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F M hsM
    ∀ (c : ℝ → InfiniteAdelicGroupPoints F M) (C : RealCharacterDual F P),
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F e) ∞ c →
    c 0 = 1 → (∀ s t, c (s + t) = c s * c t) → (∀ s m, Commute (c s) m) →
    (∀ t, ofInfinite F M (c t) ∈ RestrictionSplitCentre.canonicalSubgroup F M) →
    (∀ t, characterLog F P (map F M P l (ofInfinite F M (c t))) = t • C) →
    ∃ (n : ℕ) (z : Fin n → Z), ∀ (E : Λ → H → ℂ) (D : Set Λ),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R₀ : ℝ, ∀ lam, r.IsRegularParameter hA hT R₀ lam → E lam = hK.eisensteinSeries φ lam) →
      ∀ lam ∈ D, IsAdelicSmoothFunction F G (E lam) ∧
        ∀ (b : Gf) (hb : functionInfiniteSlice F G (E lam) b ∈ S),
        let κ := complexParameterPairing F P (halfModulusParameter F P + lam) C
        Act (monicCenterOperator hsmooth z κ) ⟨_, hb⟩ = 0

set_option maxHeartbeats 3200000 in
theorem continuedEisensteinCenterMonicEquation :
    ContinuedEisensteinCenterMonicEquationStatement hsmooth hcalc iU l r hA hT hK rho := by
  classical
  intro hMero hG hU hMul hN hρ hKmax φ hφ e hsM c C hCs hC0 hCadd hCent hSplit hLog
  obtain ⟨n, z, R₀, hSeries⟩ := regularEisensteinCenterMonicEquation hsmooth hcalc iU l r hA hT hK rho
    hG hU hMul hN hρ hKmax φ hφ hsM c C hCs hC0 hCadd hCent hSplit hLog
  refine ⟨n, z, fun E D hE hReg lam hlam => ?_⟩
  have hSmooth : IsAdelicSmoothFunction F G (E lam) :=
    (eisensteinHolomorphyAutomorphy iU r hA hT hK rho hsmooth hcalc hMero hG hU hKmax
      hN hρ φ hφ.1 E D hE hReg lam hlam).2.1
  refine ⟨hSmooth, fun b hb => ?_⟩
  let κ : Λ → ℂ := fun mu => complexParameterPairing F P (halfModulusParameter F P + mu) C
  let Eval (u : A∞) (mu : Λ) (x : G∞) := smoothSliceDifferentialValue hsmooth hcalc u (E mu) b x
  change Act (monicCenterOperator hsmooth z (κ lam)) ⟨_, hb⟩ = 0
  apply Subtype.ext
  funext x
  let T : Λ → ℂ := fun mu => κ mu ^ n * Eval 1 mu x + ∑ i : Fin n, κ mu ^ i.val * Eval (z i).val mu x
  have hT_eq (mu : Λ) (hs : functionInfiniteSlice F G (E mu) b ∈ S) :
      T mu = (Act (monicCenterOperator hsmooth z (κ mu)) ⟨_, hs⟩).val x := by
    rw [monicCenterOperator_apply]
    simp only [T, Eval, smoothSliceDifferentialValue_of_mem hsmooth hcalc _ _ b x hs,
      map_one, Module.End.one_apply]
    rfl
  let C₀ : Λ →ₗ[ℂ] ℂ :=
    { toFun := fun mu => complexParameterPairing F P mu C
      map_add' := fun _ _ => by simp only [map_add, LinearMap.add_apply]
      map_smul' := fun _ _ => by simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hEntire (k m : ℕ) (e₀ : (Fin m → ℂ) ≃ₗ[ℂ] Λ) : Differentiable ℂ ((fun mu => κ mu ^ k) ∘ e₀) := by
    change Differentiable ℂ (fun s => κ (e₀ s) ^ k)
    have hLin : Differentiable ℂ (fun s => C₀ (e₀ s)) :=
      (LinearMap.toContinuousLinearMap (C₀.comp e₀.toLinearMap)).differentiable
    have hκ : (fun s => κ (e₀ s)) = fun s => C₀ (halfModulusParameter F P) + C₀ (e₀ s) := by
      funext s
      exact map_add C₀ _ _
    have hAff : Differentiable ℂ (fun s => κ (e₀ s)) := by
      rw [hκ]
      exact (differentiable_const _).add hLin
    exact hAff.pow k
  have hD := (hE 1).isOpenDenseInCoordinates
  let : FiniteDimensional ℂ Λ := (hE 1).1
  have hTerm (k : ℕ) (u : A∞) : IsMeromorphicInCoordinatesOn (fun mu => κ mu ^ k * Eval u mu x) D :=
    UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire (hEntire k)
      (eisensteinSmoothSliceDifferentialMeromorphic hsmooth hcalc iU l r hA hT hK rho
        hMero hG hU hKmax hN hρ hφ.1 hE hReg u b x)
  have hSum := UnitaryExponent.isMeromorphicInCoordinatesOn_finsetSum (Finset.univ : Finset (Fin n))
    hD (fun i _ => hTerm i.val (z i).val)
  have hTmer : IsMeromorphicInCoordinatesOn T D := ⟨inferInstance, fun m e₀ =>
    ((hTerm n 1).2 m e₀).add_sameDomain (hSum.2 m e₀)⟩
  obtain ⟨R₁, hR₁⟩ := hReg
  have hZero := r.eqOn_of_regularParameter hA hT hG hTmer
    (UnitaryExponent.isMeromorphicInCoordinatesOn_const_zero hD) (max R₀ R₁) fun mu hmu => by
      have hs := hSeries mu (isRegularParameter_mono r hA hT (le_max_left _ _) hmu)
      have hEreg := hR₁ mu (isRegularParameter_mono r hA hT (le_max_right _ _) hmu)
      have hPoint := congrArg (fun f : S => f.val x) (hs.2 b (hs.1.2.1 b))
      change (Act (monicCenterOperator hsmooth z (κ mu)) ⟨_, hs.1.2.1 b⟩).val x = 0 at hPoint
      rw [monicCenterOperator_apply] at hPoint
      simpa only [T, Eval, hEreg, smoothSliceDifferentialValue_of_mem hsmooth hcalc _ _ b x (hs.1.2.1 b),
        map_one, Module.End.one_apply, plotSmoothCenterAction, AlgHom.comp_apply, Subalgebra.val_apply] using hPoint
  rw [← hT_eq lam hb]
  exact hZero ⟨hlam, hlam⟩

end Continuation

end Langlands.Global
