import Langlands.Global.AdelicParabolicCenterMonicEquation
import Langlands.Global.AdelicEisensteinRegularAutomorphyReduction
import Langlands.Global.AdelicSmoothIwasawaHeight
import Langlands.Automorphic.GroupSchemeActualDifferential

/-! # The monic central equation in the regular Eisenstein series -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "R" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "Rz" => plotSmoothCenterAction F G hsmooth hcalc
local notation "G∞" => InfiniteAdelicGroupPoints F G

/-- The ambient enveloping operator in the monic equation at scalar `κ`. -/
def monicCenterOperator {n : ℕ} (z : Fin n → Z) (κ : ℂ) : UEA :=
  κ ^ n • (1 : UEA) + ∑ i, κ ^ i.val • (z i).val

/-- Evaluate the actual envelope action of the monic operator on a smooth infinite slice. -/
theorem monicCenterOperator_apply {n : ℕ} (z : Fin n → Z) (κ : ℂ) (f : S) (g : G∞) :
    (R (monicCenterOperator hsmooth z κ) f).val g =
      κ ^ n * f.val g + ∑ i : Fin n, κ ^ i.val * (Rz (z i) f).val g := by
  simp only [monicCenterOperator, map_add, map_smul, map_one, map_sum, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, LinearMap.sum_apply, Submodule.coe_add,
    Pi.add_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  rfl

section RegularChamber

variable {P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P) {a : A.toGrp ⟶ M}
  (r : ParabolicRootPresentation p l a) [Mono r.data.i.hom.hom.left]
  [Fintype (relativeWeylGroup r.data.i)] [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "H" => AdelicGroupPoints F G
local notation "Gf" => FiniteAdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F P

/-- The ambient central equation of a normalized inducing twist transfers to
all smooth slices of its Eisenstein series in a sufficiently regular chamber. -/
def RegularEisensteinCenterMonicEquationStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsIso (subgroupMultiplication l iU) → 0 < N → IsClosedSubgroup rho → IsMaximalCompactSubgroup F G K →
  ∀ (φ : H → ℂ), IsSquareIntegrableInducedForm K hK.isCompact rho hsmooth hcalc p iU l φ →
  ∀ {e : ℕ} (hsM : SmoothOfRelativeDimension e M.X.hom),
    letI := fun v : InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F M hsM
    ∀ (c : ℝ → InfiniteAdelicGroupPoints F M) (C : RealCharacterDual F P),
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F e) ∞ c →
    c 0 = 1 → (∀ s t, c (s + t) = c s * c t) → (∀ s m, Commute (c s) m) →
    (∀ t, ofInfinite F M (c t) ∈ RestrictionSplitCentre.canonicalSubgroup F M) →
    (∀ t, characterLog F P (map F M P l (ofInfinite F M (c t))) = t • C) →
      ∃ (n : ℕ) (z : Fin n → Z) (R₀ : ℝ),
        ∀ lam : Λ, r.IsRegularParameter hA hT R₀ lam →
          IsAdelicSmoothFunction F G (hK.eisensteinSeries φ lam) ∧
          ∀ (b : Gf) (hb : functionInfiniteSlice F G (hK.eisensteinSeries φ lam) b ∈ S),
          let κ := complexParameterPairing F P (halfModulusParameter F P + lam) C
          R (monicCenterOperator hsmooth z κ) ⟨_, hb⟩ = 0

set_option maxHeartbeats 2000000 in
theorem regularEisensteinCenterMonicEquation :
    RegularEisensteinCenterMonicEquationStatement hsmooth hcalc iU l r hA hT hK rho := by
  intro hG hU hMul hN hρ hKmax φ hφ e hsM c C hCs hC0 hCadd hCent hSplit hLog
  have hcM := adelicDifferentialCommutator_of_smooth F M hsM
  have hHeight := hK.hasSmoothHeightPairings_of_maximalCompact hsmooth hKmax
  have hφU : IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU) φ :=
    fun u hu g => hφ.1.1 u (Subgroup.mem_sup_left hu) g
  obtain ⟨n, z, hTwist⟩ := parameterTwistCenterMonicEquation hsmooth hsM hcalc hcM iU l hK
    hG r.isCompatible.levi.isConnectedReductive r.isCompatible.parabolic hU r.isCompatible.levi hMul
    c C hCs hC0 hCadd hCent hSplit hLog
  obtain ⟨R₀, hRegular⟩ := exists_regular_eisensteinSeries_slices F G P M U A p iU l a r hA hT
    hG hU K hK rho hN hρ hsmooth hcalc φ hKmax hφ.1
  refine ⟨n, z, R₀, fun lam hlam => ⟨(hRegular lam hlam).1, ?_⟩⟩
  intro b hb κ
  apply (hRegular lam hlam).2.2.2 (monicCenterOperator hsmooth z κ) ?_ b hb
  intro b' hb'
  let f := hK.parameterTwistSlice hsmooth hHeight φ hφ.1.2.1.2.1 lam b'
  have hf : (⟨functionInfiniteSlice F G (hK.parameterTwist φ lam) b', hb'⟩ : S) = f := Subtype.ext rfl
  rw [hf]
  apply Subtype.ext
  funext g
  rw [monicCenterOperator_apply]
  exact hTwist φ hφ.1.2.1.2.1 hφU hφ.2.1 hHeight lam b' g

end RegularChamber

end Langlands.Global
