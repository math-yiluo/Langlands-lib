import Langlands.Global.AdelicLeviLinearPairingTranslation
import Langlands.Global.AdelicRelativeTruncationLeviSlice
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.ArthurTruncationL2Reduction
import Langlands.Global.AdelicSplitCentreUnitaryCharacter

/-! # Full Levi right translates in the one-factor pairing -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Finset
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.ArthurTruncation

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints PositiveRealTorus
  Automorphic.GroupSchemeFunctions ArthurParabolicSpaces ArthurRelative RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Points" => AdelicGroupPoints F G
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν

set_option quotPrecheck false

local notation "Q[" P "]" => (Fam).finsetIndex P
local notation "M[" P "]" => (Fam).M Q[P]
local notation "Par[" S "]" => (Fam).P Q[S]
local notation "incl[" R "]" => map F (M[R]) G ((Fam).l Q[R] ≫ (Fam).p Q[R])
local notation "Mₐ[" R "]" => AdelicGroupPoints F M[R]
local notation "M₁[" R "]" => normOneSubgroup F M[R]
local notation "UQ[" R "]" => NormOneRationalQuotient F M[R]
local notation "μQ[" R "]" => normOneRationalQuotientHaarMeasure F M[R]
local notation "Inv[" P "," f "]" => IsLeftInvariantUnder F G
  (parabolicQuotientSubgroup F ((Fam).p Q[P]) ((Fam).iU Q[P]) ((Fam).l Q[P])) f

local instance intrinsicTorusMono (P : Finset Roots) : Mono ((Fam).torus Q[P]).hom.hom.left :=
  ((Fam).intrinsicStandardRootData Q[P]).1.isSplitSubtorus.mono

omit [NumberField F] in
private theorem finsetIndex_val_of_subset {P : Finset Roots} (hP : P ⊆ simpleFinset ν hG hi) :
    (P : Set Roots) = Q[P].val :=
  (Set.inter_eq_left.mpr fun _ h => (mem_simpleFinset hG hi).mp (hP h)).symm

/-- The two Levi slice inputs translated simultaneously by a full adelic
Levi point, with inverse translation. -/
def relativeLeviFullRightTranslatedLinearPairing (P : Finset Roots) (Tp : V T) (φ ψ : Points → ℂ)
    (g : K) (s : Mₐ[P]) : ℂ :=
  let t := g.val⁻¹ * incl[P] s * g.val
  ∫ q : UQ[P], relativeTruncation hG hi D hK hρ P Tp (fun y => φ (y * t⁻¹)) (incl[P] q.out.val * g.val) *
    starRingEnd ℂ (ψ (incl[P] q.out.val * g.val * t⁻¹)) ∂μQ[P]

set_option maxHeartbeats 5500000 in
/-- The translated linear pairing on an ambient slice is the intrinsic
single-truncation pairing of the two translated Levi inputs. -/
theorem relativeLeviFullRightTranslatedLinearPairing_eq_intrinsic {P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (Tp : V T) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hφ : Inv[P,φ])
    (g : K) (s : Mₐ[P])
    (DL : RelativeRootReflectionData ((Fam).torus Q[P]))
    (hρL : Function.Bijective (restrictToTorus F ((Fam).torus Q[P]) ν ∅)) :
    let hL := ((Fam).isCompatible Q[P]).levi.isConnectedReductive
    let hiL := ((Fam).intrinsicStandardRootData Q[P]).1
    let hKL := (Fam).projectedLevi_isIwasawaCompact Q[P] hK
    relativeLeviFullRightTranslatedLinearPairing hG hi hν D hK hρ P Tp φ ψ g s =
      ∫ q : UQ[P], truncation hL hiL DL hKL hρL Tp
        (fun m => φ (incl[P] (m * s⁻¹) * g.val)) q.out.val *
          starRingEnd ℂ (ψ (incl[P] (q.out.val * s⁻¹) * g.val)) ∂μQ[P] := by
  intro hL hiL hKL
  let t := g.val⁻¹ * incl[P] s * g.val
  let r (f : Points → ℂ) (y : Points) := f (y * t⁻¹)
  have hr (f : Points → ℂ) (m : Mₐ[P]) : r f (incl[P] m * g.val) = f (incl[P] (m * s⁻¹) * g.val) := by
    simp only [r, t, map_mul, map_inv]
    congr 1
    group
  have hPval := finsetIndex_val_of_subset hG hi hν hP
  have hslice (m : Mₐ[P]) :
      relativeTruncation hG hi D hK hρ P Tp (r φ) (incl[P] m * g.val) =
        truncation hL hiL DL hKL hρL Tp (fun w => r φ (incl[P] w * g.val)) m :=
    (Fam).relativeTruncation_eq_truncation_leviSlice Q[P] D hK hρ hPval Tp (φ := r φ)
      (hφc.comp (continuous_id.mul continuous_const))
      (fun z hz y => by simpa only [r, mul_assoc] using hφ z hz (y * t⁻¹)) DL hρL m g
  unfold relativeLeviFullRightTranslatedLinearPairing
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  change relativeTruncation hG hi D hK hρ P Tp (r φ) (incl[P] q.out.val * g.val) *
    starRingEnd ℂ (r ψ (incl[P] q.out.val * g.val)) = _
  rw [hslice, hr, funext (hr φ)]

set_option maxHeartbeats 4200000 in
/-- If the central exponents sum to zero after conjugation, the positive
split-centre factor of a simultaneous right translate cancels in the
pairing. This reduces general archimedean curves to norm-one translates. -/
theorem relativeLeviFullRightTranslatedLinearPairing_eq_normOne {P : Finset Roots}
    (hP : P ⊆ simpleFinset ν hG hi) (Tp : V T) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hφ : Inv[P,φ])
    (x x' : ComplexCharacterParameter F Par[P]) (hx : x + parameterConj F _ x' = 0)
    (hφx : ∀ a ∈ canonicalSubgroup F M[P], ∀ z,
      φ (incl[P] a * z) = parameterPower F _ x (map F _ _ ((Fam).l Q[P]) a) * φ z)
    (hψx : ∀ a ∈ canonicalSubgroup F M[P], ∀ z,
      ψ (incl[P] a * z) = parameterPower F _ x' (map F _ _ ((Fam).l Q[P]) a) * ψ z)
    (g : K) (ξ : Mₐ[P]) :
    let hL := ((Fam).isCompatible Q[P]).levi.isConnectedReductive
    letI : IsAffine (M[P]).X.left := hL.affineScheme
    let s := ((intrinsicNormOneDecomposition F M[P] hL).symm ξ).2
    relativeLeviFullRightTranslatedLinearPairing hG hi hν D hK hρ P Tp φ ψ g ξ =
      relativeLeviRightTranslatedLinearPairing hG hi hν D hK hρ P Tp φ ψ g s := by
  intro hL s
  let : IsAffine (M[P]).X.left := hL.affineScheme
  let : IsAffineHom (M[P]).X.hom := hL.isAffineHom
  let tL := (Fam).torus Q[P]
  let hiL := ((Fam).intrinsicStandardRootData Q[P]).1
  let hνL := ((Fam).intrinsicStandardRootData Q[P]).2.1
  let : Mono tL.hom.hom.left := hiL.isSplitSubtorus.mono
  obtain ⟨DL, _⟩ := relativeRootReflectionExistence F M[P] hL T tL hiL
  let hρL := bijective_restrictToTorus_minimal F M[P] T tL ν hL hiL hνL
  let hKL := (Fam).projectedLevi_isIwasawaCompact Q[P] hK
  let e := intrinsicNormOneDecomposition F M[P] hL
  let b := (e.symm ξ).1
  let a := positivePointMap F M[P] (canonicalTorus F M[P]) (canonicalComponent F M[P]) b
  have haξ : a * s.val = ξ := (intrinsicNormOneDecomposition_apply F M[P] hL (e.symm ξ)).symm.trans
    (e.apply_symm_apply ξ)
  have ha : a ∈ canonicalSubgroup F M[P] := by
    rw [canonicalSubgroup_eq_imageSubgroup]
    exact ⟨b.val, b.property, rfl⟩
  let rt (s₀ : Mₐ[P]) (f : Points → ℂ) (z : Points) := f (z * (g.val⁻¹ * incl[P] s₀ * g.val)⁻¹)
  let l := map F _ _ ((Fam).l Q[P])
  let c := parameterPower F (Par[P]) x (l a⁻¹)
  let c' := parameterPower F (Par[P]) x' (l a⁻¹)
  have hrt (s₀ m : Mₐ[P]) (f : Points → ℂ) :
      rt s₀ f (incl[P] m * g.val) = f (incl[P] (m * s₀⁻¹) * g.val) := by
    unfold rt
    simp only [map_mul, map_inv]
    congr 1
    group
  have hcentral (m : Mₐ[P]) : m * ξ⁻¹ = a⁻¹ * (m * s.val⁻¹) := by
    rw [← haξ, mul_inv_rev, ← mul_assoc]
    exact Subgroup.mem_center_iff.mp (RestrictionSplitCentre.canonicalSubgroup_le_center F M[P] (inv_mem ha)) _
  have hshift (f : Points → ℂ) (lam₀ : ComplexCharacterParameter F Par[P])
      (hf : ∀ z, f (incl[P] a⁻¹ * z) = parameterPower F _ lam₀ (l a⁻¹) * f z) :
      (fun m => rt ξ f (incl[P] m * g.val)) = fun m =>
        parameterPower F _ lam₀ (l a⁻¹) * rt s.val f (incl[P] m * g.val) := by
    funext m
    rw [hrt, hrt, hcentral, map_mul, mul_assoc, hf]
  have hshφ := hshift φ x (hφx a⁻¹ (inv_mem ha))
  have hshψ := hshift ψ x' (hψx a⁻¹ (inv_mem ha))
  have hPval := finsetIndex_val_of_subset hG hi hν hP
  have hslice (s₀ m : Mₐ[P]) :
      relativeTruncation hG hi D hK hρ P Tp (rt s₀ φ) (incl[P] m * g.val) =
        truncation hL hiL DL hKL hρL Tp (fun w => rt s₀ φ (incl[P] w * g.val)) m :=
    (Fam).relativeTruncation_eq_truncation_leviSlice Q[P] D hK hρ hPval Tp (φ := rt s₀ φ)
      (hφc.comp (continuous_id.mul continuous_const))
      (fun z hz y => by simpa only [rt, mul_assoc] using hφ z hz (y * (g.val⁻¹ * incl[P] s₀ * g.val)⁻¹)) DL hρL m g
  have hcoef : c * starRingEnd ℂ c' = 1 := by
    rw [show c = parameterPower F (Par[P]) x (l a⁻¹) from rfl,
      show c' = parameterPower F (Par[P]) x' (l a⁻¹) from rfl,
      StandardParabolicFamily.conj_parameterPower, ← InducedInnerProductIntegrable.parameterPower_add, hx,
      InducedInnerProductIntegrable.parameterPower_zero]
  unfold relativeLeviFullRightTranslatedLinearPairing relativeLeviRightTranslatedLinearPairing
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  let m := (q.out : M₁[P]).val
  change relativeTruncation hG hi D hK hρ P Tp (rt ξ φ) (incl[P] m * g.val) *
      starRingEnd ℂ (rt ξ ψ (incl[P] m * g.val)) =
    relativeTruncation hG hi D hK hρ P Tp (rt s.val φ) (incl[P] m * g.val) *
      starRingEnd ℂ (rt s.val ψ (incl[P] m * g.val))
  rw [hslice, hslice, hshφ, congrFun hshψ m, truncation_const_mul, map_mul]
  change (c * _) * (starRingEnd ℂ c' * _) = _
  rw [show ∀ u v : ℂ, c * u * (starRingEnd ℂ c' * v) = (c * starRingEnd ℂ c') * (u * v) from
    fun u v => by ring, hcoef, one_mul]

set_option maxHeartbeats 4200000 in
/-- With cancelling central exponents, the same finite relative
exponents and degree bound work for every full Levi right translate. -/
theorem exists_relativeLeviFullRightTranslatedLinearPairing_difference (P : Finset Roots)
    (hP : P ⊆ simpleFinset ν hG hi) (k k' : P.powerset → ℕ) (n : ℕ)
    (lam : ∀ R : P.powerset, Fin (k R) → ComplexCharacterParameter F Par[R.val])
    (lam' : ∀ R : P.powerset, Fin (k' R) → ComplexCharacterParameter F Par[R.val])
    (hedge : ∀ R : P.powerset, HasRegularRelativePairLabels hG hi hν D (SQ := P) (lam R) (lam' R)) :
    ∃ (S : Finset (V T →ₗ[ℝ] ℂ)), 0 ∉ S ∧ ∃ d : ℕ,
    ∀ (Tp : V T) (φ ψ : Points → ℂ), Continuous φ → Inv[P,φ] → Continuous ψ → Inv[P,ψ] →
    ∀ (x x' : ComplexCharacterParameter F Par[P]), x + parameterConj F _ x' = 0 →
    (∀ a ∈ canonicalSubgroup F M[P], ∀ z,
      φ (incl[P] a * z) = parameterPower F _ x (map F _ _ ((Fam).l Q[P]) a) * φ z) →
    (∀ a ∈ canonicalSubgroup F M[P], ∀ z,
      ψ (incl[P] a * z) = parameterPower F _ x' (map F _ _ ((Fam).l Q[P]) a) * ψ z) →
    ∀ (f : ∀ R : P.powerset, Fin (k R) → Points → ℂ)
      (f' : ∀ R : P.powerset, Fin (k' R) → Points → ℂ),
    (∀ (R : P.powerset) j, (Fam).HasPolynomialOrbit Q[R.val] (lam R j) n (f R j)) →
    (∀ (R : P.powerset) j, (Fam).HasPolynomialOrbit Q[R.val] (lam' R j) n (f' R j)) →
    (∀ R : P.powerset, (Fam).constantTerm Q[R.val] φ = ∑ j, f R j) →
    (∀ R : P.powerset, (Fam).constantTerm Q[R.val] ψ = ∑ j, f' R j) →
    ∀ g : K,
    (let indexLe (R : P.powerset) : Q[R.val] ≤ Q[P] :=
      Set.inter_subset_inter_left _ (Finset.coe_subset.mpr (Finset.mem_powerset.mp R.property))
     let Γ (R : P.powerset) := parabolicRationalNormOneSubgroup
       (((Fam).intrinsicStandardFamily Q[P]).p ((Fam).intrinsicStandardIndex Q[P] Q[R.val] (indexLe R)))
     ∀ (R : P.powerset) (X : V T),
      Integrable (fun q : LeftCosetSpace (Γ R) =>
        relativeLeviGammaTranslateKernel hG hi hν D hK hρ R.val P Tp φ ψ g 1 X q.out)
        (LeftCosetSpace.haarQuotientMeasure (Γ R) (isDiscrete_parabolicRationalNormOneSubgroup _))) →
    ∀ s : Mₐ[P], Langlands.Analysis.IsPolyExpWithin (↑S : Set (V T →ₗ[ℝ] ℂ)) d
      (fun X => relativeLeviFullRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g s -
        relativeLeviFullRightTranslatedLinearPairing hG hi hν D hK hρ P (Tp + X) φ ψ g 1) := by
  obtain ⟨S, hS, d, hd⟩ := relativeLeviLinearPairingTranslation hG hi hν D hK hρ P hP k k' n lam lam' hedge
  refine ⟨S, hS, d, fun Tp φ ψ hφc hφ hψc hψ x x' hxx' hφx hψx f f' hf hf' hc hc' g hint s => ?_⟩
  let hL := ((Fam).isCompatible Q[P]).levi.isConnectedReductive
  let : IsAffine (M[P]).X.left := hL.affineScheme
  let s₁ := ((intrinsicNormOneDecomposition F M[P] hL).symm s).2
  refine (hd Tp φ ψ hφc hφ hψc hψ f f' hf hf' hc hc' g hint s₁).congr fun X => ?_
  rw [relativeLeviFullRightTranslatedLinearPairing_eq_normOne hG hi hν D hK hρ hP (Tp + X)
    hφc hφ x x' hxx' hφx hψx g s]
  rfl

end Langlands.Global.ArthurTruncation
