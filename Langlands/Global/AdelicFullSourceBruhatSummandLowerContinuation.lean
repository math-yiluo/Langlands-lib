import Langlands.Global.AdelicFullSourceBruhatSummandLowerExpansion
import Langlands.Global.AdelicRelativeBruhatRegularPatch
import Langlands.Global.AdelicRelativeAmbientParameterProduct
import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.Meromorphic.CoordinateGluing

/-! # Continuation of the lower Eisenstein expansion of a full-source Bruhat summand -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {fam : StandardParabolicFamily F G}
  {K : Subgroup (AdelicGroupPoints F G)}
  {I Q : StandardIndex F G fam.i fam.ν} (b : fam.StandardBruhatConstantTermData I Q)

local notation "A" => AdelicGroupPoints F G
local notation "M" => fam.M Q
local notation "B" => AdelicGroupPoints F M
local notation "low" => fam.intrinsicStandardFamily Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "KM" => K.comap (map F M G j).toMonoidHom
local notation "Param[" J "]" => ComplexCharacterParameter F (fam.P J)

attribute [local instance] isClosedImmersion_p closedU

local instance lowerContinuationIsAffineHomLevi : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance lowerContinuationIsAffineLevi : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance lowerContinuationFiniteTypeLevi : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

local notation "root[" sfam "," J "]" =>
  (⟨⟨(sfam).T, (sfam).i, (sfam).ν, (J).val, (sfam).f J⟩, (sfam).isCompatible J⟩ :
    ParabolicRootPresentation ((sfam).p J) ((sfam).l J) ((sfam).a J))

local instance lowerContinuationMonoSplit : Mono (low).i.hom.hom.left := (low).maximalSplit.isSplitSubtorus.mono
local instance lowerContinuationFintypeWeyl : Fintype (relativeWeylGroup (low).i) :=
  @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
local instance lowerContinuationMonoRoot (J : StandardIndex F M (low).i (low).ν) :
    Mono (CommGroupScheme.groupHom ((low).f J)).hom.hom.left := (root[low,J]).mono_groupHom_f

variable (w : b.FullSourceIndex)

local notation "J" => b.targetIndex w.val
local notation "L" => fam.intrinsicStandardIndex Q J (b.targetIndex_le w.val)
local notation "rL" => root[low,L]
local notation "hT" => fam.maximalSplit.isSplitSubtorus.1
local notation "hAL" => ((low).isCompatible L).splitComponent.1.isSplitSubtorus.1
local notation "transParam" => ((fam.intrinsicNestedParameterEquiv (b.targetIndex_le w.val)).toLinearMap.comp
  (b.transportedParameter w.val))

variable (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hTr : IsSplitTorus r.data.T.toGrp)
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
  (hI : IsIwasawaCompact (fam.p I) K)
  (hJ : IsIwasawaCompact (fam.p (b.targetIndex w.val)) K)
  (hL : IsIwasawaCompact ((fam.intrinsicStandardFamily Q).p
      (fam.intrinsicStandardIndex Q (b.targetIndex w.val) (b.targetIndex_le w.val)))
    (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM

/-- Assume finite expansions of intertwining operators on square-integrable inducing forms.
For a square-integrable inducing form of the source parabolic there are finitely many fixed
square-integrable inducing forms of the intrinsic target parabolic in the outer Levi,
coefficients meromorphic in the parameter with a domain containing the imaginary axis, and
continuous bounded coefficients on the compact subgroup, with three properties. First, on the
regular region every normalized outer Levi slice of the full-source Bruhat summand is the
transported parameter power of the lifted split point times the finite combination of the
lower Eisenstein series. Second, the transported restricted parameter of an imaginary
parameter is imaginary. Third, the same slice identity holds, at each parameter of the common
domain of holomorphy, for every meromorphic family that agrees with the summand on a regular
region and all meromorphic families that agree with the lower Eisenstein series on regular
regions. -/
def FullSourceBruhatSummandLowerContinuationStatement : Prop :=
  IntertwiningSquareIntegrableExpansionStatement →
  ∀ (hMax : IsMaximalCompactSubgroup F G K) (hMaxM : IsMaximalCompactSubgroup F M KM),
    IsIwasawaCompact ((low).p (low).bot) KM → IsClosedSubgroup rho →
  ∀ φ : A → ℂ,
    IsSquareIntegrableInducedForm K hMax.1 rho hsmooth hcalc (fam.p I) (fam.iU I) (fam.l I) φ →
    ∃ (κ : Type) (_ : Fintype κ) (v : κ → B → ℂ) (coeff : κ → Param[I] → ℂ) (c : κ → K → ℂ)
      (D : Set Param[I]) (C R Rₗ : ℝ),
      (∀ a, IsSquareIntegrableInducedForm KM hMaxM.1 rhoM hsM hcM
        ((low).p L) ((low).iU L) ((low).l L) (v a)) ∧
      Set.range (imaginaryParameter F (fam.P I)) ⊆ D ∧
      (∀ a, IsMeromorphicInCoordinatesOn (coeff a) D) ∧
      (∀ a, Continuous (c a)) ∧ (∀ a k, ‖c a k‖ ≤ C) ∧
      (∀ lam, (rL).IsRegularParameter hAL hT Rₗ lam →
        ∀ a m, Summable (hL.eisensteinTerm (v a) lam m)) ∧
      (∀ lam : Param[I], r.IsRegularParameter hA hTr R lam →
        (rL).IsRegularParameter hAL hT Rₗ (transParam lam) →
        ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (m : B),
          fam.normalizedRelativeLeviSlice x k (b.summand hKmin w.val φ lam) m =
            parameterPower F (fam.P J) (b.transportedParameter w.val lam)
                (fam.liftedRelativeSplitPoint (b.targetIndex_le w.val) x).val *
              ∑ a, coeff a lam * c a k * hL.eisensteinSeries (v a) (transParam lam) m) ∧
      (∀ mu : RealCharacterParameter F (fam.P I),
        transParam (imaginaryParameter F (fam.P I) mu) ∈
          Set.range (imaginaryParameter F ((low).P L))) ∧
      ∀ (term : Param[I] → A → ℂ) (Dt : Set Param[I])
        (Eₗ : κ → ComplexCharacterParameter F ((low).P L) → B → ℂ)
        (Dₗ : Set (ComplexCharacterParameter F ((low).P L))),
        (∀ g, IsMeromorphicInCoordinatesOn (fun lam => term lam g) Dt) →
        (∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hTr R lam →
          term lam = b.summand hKmin w.val φ lam) →
        (∀ a m, IsMeromorphicInCoordinatesOn (fun mu => Eₗ a mu m) Dₗ) →
        (∀ a, ∃ R : ℝ, ∀ mu, (rL).IsRegularParameter hAL hT R mu →
          Eₗ a mu = hL.eisensteinSeries (v a) mu) →
        ∀ lam ∈ Dt, lam ∈ D → transParam lam ∈ Dₗ →
          ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (m : B),
            fam.normalizedRelativeLeviSlice x k (term lam) m =
              parameterPower F (fam.P J) (b.transportedParameter w.val lam)
                  (fam.liftedRelativeSplitPoint (b.targetIndex_le w.val) x).val *
                ∑ a, coeff a lam * c a k * Eₗ a (transParam lam) m

include hI hJ in
set_option maxHeartbeats 4000000 in
theorem fullSourceBruhatSummandLowerContinuation :
    b.FullSourceBruhatSummandLowerContinuationStatement w r hA hTr hKmin hL rho hsmooth hcalc := by
  classical
  intro hE hMax hMaxM hKM hrho φ hφ
  obtain ⟨κ, hκ, v, coeff, c, D, C, R, Rₗ, hv, hD, hco, hc, hcC, hsum, hid⟩ :=
    b.fullSourceBruhatSummandLowerExpansion w r hA hTr hKmin hI hJ hL rho hsmooth hcalc
      hE hMax hMaxM hKM hrho φ hφ
  obtain ⟨-, e, -, he, him, -⟩ := b.fullSourceBruhatSummandEisenstein w hKmin hI hJ hL
  have hee (u : Param[I]) : e u = b.transportedParameter w.val u := by
    rw [← he]; rfl
  let eL : Param[I] ≃ₗ[ℂ] ComplexCharacterParameter F ((low).P L) :=
    e.trans (fam.intrinsicNestedParameterEquiv (b.targetIndex_le w.val))
  have heL (u : Param[I]) : eL u = transParam u := by
    change fam.intrinsicNestedParameterEquiv (b.targetIndex_le w.val) (e u) = _
    rw [hee]; rfl
  refine ⟨κ, hκ, v, coeff, c, D, C, R, Rₗ, hv, hD, hco, hc, hcC, hsum, hid, fun mu => ?_, ?_⟩
  · obtain ⟨z, hz⟩ := him mu
    rw [← heL]
    change fam.intrinsicNestedParameterEquiv (b.targetIndex_le w.val) (e _) ∈ _
    rw [← hz, show fam.intrinsicNestedParameterEquiv (b.targetIndex_le w.val)
        (imaginaryParameter F (fam.P J) z) =
      parameterRestrict (fam.intrinsicNestedParabolicHom (b.targetIndex_le w.val))
        (imaginaryParameter F (fam.P J) z) from
      LinearMap.congr_fun (fam.intrinsicNestedParameterEquiv_toLinearMap (b.targetIndex_le w.val)) _,
      ← imaginaryParameter_pullback]
    exact mem_range_self _
  intro term Dt Eₗ Dₗ hterm hreg hEₗ hEₗreg lam hlamDt hlamD hlamL x k m
  obtain ⟨Rt, hRt⟩ := hreg
  choose Rs hRs using hEₗreg
  obtain ⟨Rmax, hRmax⟩ := (Set.finite_range Rs).bddAbove
  let g := fam.relativeSplitAdelicPoint Q x * map F M G j m * k.val
  let bx := fam.relativeParabolicSplitPoint Q ((fam.relativeSplitCoordinatesEquiv Q).symm x)
  let cc := (fam.halfModulus Q (bx * map F M (fam.P Q) (fam.l Q) m))⁻¹
  let pt := (fam.liftedRelativeSplitPoint (b.targetIndex_le w.val) x).val
  have hfin : FiniteDimensional ℂ Param[I] := (hterm g).1
  have hfinJ : FiniteDimensional ℂ Param[J] := e.finiteDimensional
  let lhs (u : Param[I]) := cc * term u g
  let rhs (u : Param[I]) := parameterPower F (fam.P J) (b.transportedParameter w.val u) pt *
    ∑ a, coeff a u * c a k * Eₗ a (transParam u) m
  have hLhs : IsMeromorphicInCoordinatesOn lhs Dt := by
    change IsMeromorphicInCoordinatesOn ((fun _ : Param[I] => cc) * (fun u => term u g)) Dt
    simpa only [univ_inter] using (isMeromorphicInCoordinatesOn_const cc).mul (hterm g)
  have hPow : IsMeromorphicInCoordinatesOn
      (fun u : Param[I] => parameterPower F (fam.P J) (b.transportedParameter w.val u) pt) univ := by
    have h := (isMeromorphicInCoordinatesOn_parameterPower (F := F) (P := fam.P J) pt).comp_linearEquiv e
    rw [preimage_univ] at h
    convert h using 1
    funext u
    simp only [Function.comp_apply, hee]
  have hTermA (a : κ) : IsMeromorphicInCoordinatesOn
      (fun u : Param[I] => coeff a u * c a k * Eₗ a (transParam u) m) (D ∩ eL ⁻¹' Dₗ) := by
    have h := ((hco a).mul (isMeromorphicInCoordinatesOn_const (X := Param[I]) (c a k))).mul
      ((hEₗ a m).comp_linearEquiv eL)
    rw [inter_univ] at h
    convert h using 1
    funext u
    simp only [Pi.mul_apply, Function.comp_apply, heL]
  have hRhs : ∃ S : Set Param[I], D ∩ eL ⁻¹' Dₗ ⊆ S ∧ IsMeromorphicInCoordinatesOn rhs S := by
    rcases isEmpty_or_nonempty κ with hκe | ⟨⟨a₀⟩⟩
    · refine ⟨univ, subset_univ _, ?_⟩
      have h0 : rhs = fun _ => 0 := by
        funext u
        simp only [rhs, Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
      rw [h0]
      exact isMeromorphicInCoordinatesOn_const 0
    · refine ⟨D ∩ eL ⁻¹' Dₗ, subset_rfl, ?_⟩
      have hS := (hTermA a₀).isOpenDenseInCoordinates
      have hsum := IsMeromorphicInCoordinatesOn.sum Finset.univ hS (fun a _ => hTermA a)
      have h := hPow.mul hsum
      rw [univ_inter] at h
      convert h using 1
      funext u
      simp only [rhs, Pi.mul_apply, Finset.sum_apply]
  obtain ⟨S, hsub, hRhsS⟩ := hRhs
  let hfree : Module.Free ℂ Param[I] := Module.Free.of_divisionRing ℂ Param[I]
  let e₀ : (Fin (Module.finrank ℂ Param[I]) → ℂ) ≃ₗ[ℂ] Param[I] :=
    (Module.finBasis ℂ Param[I]).equivFun.symm
  obtain ⟨O, hO, hne, hOreg⟩ := b.relativeBruhatRegularPatch w.val r hA hTr e₀
    (max R Rt) (max Rₗ Rmax)
  have hEq : EqOn lhs rhs (Dt ∩ S) := by
    apply hLhs.eqOn_of_eqOn_open hRhsS e₀ hO hne
    intro s hs
    obtain ⟨h1, h2⟩ := hOreg s hs.1
    have hsR : r.IsRegularParameter hA hTr R (e₀ s) :=
      fun α hα => (le_max_left _ _).trans_lt (h1 α hα)
    have hsRt : r.IsRegularParameter hA hTr Rt (e₀ s) :=
      fun α hα => (le_max_right _ _).trans_lt (h1 α hα)
    have hsL : (rL).IsRegularParameter hAL hT Rₗ (transParam (e₀ s)) :=
      fun α hα => (le_max_left _ _).trans_lt (h2 α hα)
    have hsA (a : κ) : (rL).IsRegularParameter hAL hT (Rs a) (transParam (e₀ s)) :=
      fun α hα => ((hRmax ⟨a, rfl⟩).trans (le_max_right _ _)).trans_lt (h2 α hα)
    change cc * term (e₀ s) g = rhs (e₀ s)
    rw [hRt _ hsRt]
    have h := hid (e₀ s) hsR hsL x k m
    refine h.trans ?_
    simp only [rhs]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [hRs a _ (hsA a)]
  exact hEq ⟨hlamDt, hsub ⟨hlamD, by rw [mem_preimage, heL]; exact hlamL⟩⟩

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
