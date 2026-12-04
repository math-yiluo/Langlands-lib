import Langlands.Global.AdelicRelativeEisensteinGenericLeviExpansion
import Langlands.Global.AdelicReferenceIwasawaCompact

/-! # Intrinsic Levi slices for relative Eisenstein series at arbitrary maximal compact -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam I J) (h : I ≤ J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (fam.p I) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsG : SmoothOfRelativeDimension d G.X.hom)

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "M" => fam.M J
local notation "P" => fam.P I
local notation "GA" => AdelicGroupPoints F G
local notation "MA" => AdelicGroupPoints F M
local notation "low" => fam.intrinsicStandardFamily J
local notation "I₀" => fam.intrinsicStandardIndex J I h
local notation "t₀" => t.intrinsicPresentation h
local notation "mHom" => (fam.l J ≫ fam.p J)
local notation "mG" => map F M G mHom
local notation "uG" => map F (fam.U J) G (fam.iU J ≫ fam.p J)
local notation "pParam" => ComplexCharacterParameter F P
local notation "qParam" => ComplexCharacterParameter F ((low).P I₀)
local notation "πC" => parameterRestrict (F := F) (t₀).ambientParabolicHom
local notation "hsM" => fam.leviSmooth J
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsG
local notation "scale" => fun m : MA => parameterPower F (fam.P J)
  (halfModulusParameter F (fam.P J)) (map F M (fam.P J) (fam.l J) m)

private local instance : IsAffineHom (M).X.hom :=
  (fam.isCompatible J).levi.isConnectedReductive.isAffineHom

set_option maxHeartbeats 3200000 in
/-- The given relative continuation at an arbitrary maximal compact is, after one right
translation, a finite combination of intrinsic Levi series at a reference compact.
The common parameter domain has open dense trace on the imaginary slice. -/
def RelativeEisensteinReferenceSlicesStatement : Prop :=
  0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  ∀ ψ : GA → ℂ,
    IsSquareIntegrableInducedForm K hK.isCompact rho hsG calcG (fam.p I) (fam.iU I) (fam.l I) ψ →
    ∀ (E : pParam → GA → ℂ) (D : Set pParam),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) D) →
      (∃ R : ℝ, ∀ lam, t.IsIntrinsicRegularParameter h R lam →
        E lam = t.relativeEisensteinSeries (hK.parameterTwist ψ lam)) →
      ∃ (L : Subgroup GA) (hbot : IsIwasawaCompact (fam.p fam.bot) L)
        (_ : IsMaximalCompactSubgroup F G L)
        (hLevi : ∀ S, IsMaximalCompactSubgroup F (fam.M S)
          (L.comap (map F (fam.M S) G (fam.l S ≫ fam.p S)).toMonoidHom))
        (b : InfiniteAdelicGroupPoints F G),
      let KM := L.comap (mG).toMonoidHom
      let hKM := t.intrinsicPresentation_isIwasawaCompact h hbot (hLevi J)
      let r := intrinsicRootPresentation (fam := fam) h
      letI := (low).mono_i
      letI := @Fintype.ofFinite _ ((low).connectedReductive.finite_relativeWeylGroup _ (low).maximalSplit)
      letI := r.mono_groupHom_f
      ∃ (n : ℕ) (k : Fin n → ℕ) (v : ∀ j, Fin (k j) → MA → ℂ)
        (S : ∀ j, Fin (k j) → qParam → MA → ℂ) (U : ∀ j, Fin (k j) → Set qParam)
        (c : pParam → L → ∀ j, Fin (k j) → ℂ),
        (∀ j a, IsSquareIntegrableInducedForm KM (hLevi J).1 (rho.restrict mHom) hsM calcM
          ((low).p I₀) ((low).iU I₀) ((low).l I₀) (v j a)) ∧
        (∀ j a m, IsMeromorphicInCoordinatesOn (fun lam => S j a lam m) (U j a)) ∧
        (∀ j a, ∃ R : ℝ, ∀ lam, r.IsRegularParameter
          ((low).isCompatible I₀).splitComponent.1.1.1 (low).maximalSplit.isSplitSubtorus.1 R lam →
            S j a lam = hKM.eisensteinSeries (v j a) lam) ∧
        let U₀ := ⋂ j, ⋂ a, πC ⁻¹' U j a
        (∀ {m : ℕ} (e : (Fin m → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P),
          IsOpen ((imaginaryParameter F P ∘ e) ⁻¹' U₀) ∧ Dense ((imaginaryParameter F P ∘ e) ⁻¹' U₀)) ∧
        ∀ lam ∈ D ∩ U₀, ∀ (u : AdelicGroupPoints F (fam.U J)) (m : MA) (l : L),
          E lam ((uG u * (mG m * l.val)) * ofInfinite F G b) =
            scale m * ∑ j, ∑ a, c lam l j a * S j a (πC lam) m

set_option maxHeartbeats 6200000 in
theorem relativeEisensteinReferenceSlices :
    t.RelativeEisensteinReferenceSlicesStatement h hK rho hsG := by
  classical
  intro hN hρ hKmax ψ hψ E D hE hReg
  obtain ⟨L, hL, hLevi, -⟩ := fam.referenceIwasawaCompact
  let hbot : IsIwasawaCompact (fam.p fam.bot) L := ⟨hL.1.1, hL.2⟩
  let hLI := fam.isIwasawaCompact_of_bot hbot I
  obtain ⟨b, n, φ, ell, hφ, hCompare⟩ :=
    t.relativeEisensteinCompactContinuation h hK hLI hKmax hL.1 rho hsG calcG ψ hψ
  have hSlices (j : Fin n) :=
    t.relativeEisensteinGenericLeviExpansion h hLI rho hsG hbot hN hρ hL.1 hLevi (φ j) (hφ j)
  choose k v S U C S' hv hS hSreg hSImag hC hS'Mer hS'Imag hSlice hS'Reg using hSlices
  choose R hR using hS'Reg
  let B : ℝ := ∑ j, max (R j) 0
  have hB (j : Fin n) : R j ≤ B :=
    (le_max_left _ _).trans (Finset.single_le_sum (f := fun i => max (R i) 0)
      (fun i _ => le_max_right _ _) (Finset.mem_univ _))
  let V (j : Fin n) : Set pParam := ⋂ a, πC ⁻¹' U j a
  let c (lam : pParam) (l : L) (j : Fin n) (a : Fin (k j)) := Complex.exp (ell j lam) * C j l a
  refine ⟨L, hbot, hL.1, hLevi, b, n, k, v, S, U, c, hv, hS, hSreg, ?_, ?_⟩
  · intro m e
    change IsOpen ((imaginaryParameter F P ∘ e) ⁻¹' ⋂ j, V j) ∧
      Dense ((imaginaryParameter F P ∘ e) ⁻¹' ⋂ j, V j)
    rw [preimage_iInter]
    exact ⟨isOpen_iInter_of_finite (fun j => (hS'Imag j e).1),
      dense_iInter_of_isOpen (fun j => (hS'Imag j e).1) (fun j => (hS'Imag j e).2)⟩
  · intro lam hlam u m l
    have hReg' : ∃ B, ∀ lam, t.IsIntrinsicRegularParameter h B lam → ∀ j,
        S' j lam = t.relativeEisensteinSeries (hLI.parameterTwist (φ j) lam) ∧
          t.HasSummableRelativeSeries (hLI.parameterTwist (φ j) lam) := by
      refine ⟨B, fun lam hl j => hR j lam ?_⟩
      exact fun α hα => (hB j).trans_lt (hl α hα)
    let g := uG u * (mG m * l.val)
    change E lam (g * ofInfinite F G b) = _
    rw [hCompare E D S' V hE hS'Mer hReg hReg' lam hlam g]
    simp only [g, hSlice _ _ (mem_iInter.mp hlam.2 _) u m l, Finset.mul_sum, c]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl fun a _ => by ring

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
