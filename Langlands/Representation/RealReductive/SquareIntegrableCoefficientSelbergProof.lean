import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.ConstantTermXiEstimate
import Langlands.Representation.RealReductive.InnerTypeRegularCartanProof
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.ParabolicOrbitalVanishingProof
import Langlands.Representation.RealReductive.RegularCartanLeviDescentProof
import Langlands.Representation.RealReductive.RegularCartanOrbitalMeasureProof
import Langlands.Representation.RealReductive.SelbergCartanTransport
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientDecayProof
import Langlands.Representation.RealReductive.SquareIntegrableCoefficientSelbergStatement

/-! # The Selberg principle for square-integrable coefficients -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup
open scoped _root_.InnerProductSpace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The order-zero coefficient estimates imply vanishing on non-elliptic regular orbits
by passage to a Cartan and integration in parabolic coordinates. -/
theorem squareIntegrableCoefficientSelberg_of_decay
    (hDecay : SquareIntegrableCoefficientDecayStatement.{u,v,w} R) :
    SquareIntegrableCoefficientSelbergStatement.{u,v,w} R := by
  intro hI μ hμ π hπ dπ hdπ x hx y hy hyZ hLp γ hreg hn
  obtain ⟨d⟩ := R.nonempty_iwasawaCoordinates
  let f (g : G) := ⟪x, π.action g y⟫_ℂ
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ x
  have hf : IsEnvelopingCenterFiniteFunction R f :=
    isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ hdπ ℓ ⟨y,hy⟩ hyZ
  have hb : RapidXiDecay d (fun g : R.zeroGroup => f g) := by
    intro r hr
    have hν := hDecay hI d μ hμ π hπ dπ hdπ x hx y hy hyZ hLp r hr
    exact ⟨_, ENNReal.toReal_nonneg, HarishChandraSchwartz.norm_le_of_nu
      (Ξ := fun g : R.zeroGroup => sphericalXi d g) (σ := fun g : R.zeroGroup => R.cartanLength g)
      (fun g => sphericalXi_pos d g) (fun g => R.cartanLength_nonneg g) hν.ne⟩
  obtain ⟨a, ha⟩ := ((innerTypeRegularCartan R hI).2 γ hreg).2
  apply orbitalIntegralOn_eq_zero_of_conj μ γ a
  intro m
  let δ := a * γ * a⁻¹
  have hδ : R.IsRegular (δ : G) := (R.isRegular_conjugate_iff a γ).mpr hreg
  have hnδ : ¬ R.IsEllipticRegular (δ : G) := not_isEllipticRegular_conj a hn
  let 𝔥 := R.fixedSubalgebra (δ : G)
  have hm := R.mem_cartanSubgroup_fixedSubalgebra δ
  have hDescent := regularCartanLeviDescent R hI 𝔥
  have hne : ¬ R.IsEllipticCartan 𝔥 := fun h => hnδ (hDescent.1 h δ hm hδ)
  obtain ⟨P, _, hs, hsplit⟩ := hDescent.2 ha
  obtain ⟨H, hH⟩ := P.exists_nonzero_splitZeroPart ha hs hne
  obtain ⟨t, y₀, _, _, ht⟩ := hsplit δ hm hδ
  have hMeasure := regularCartanOrbitalMeasure R P
  let Y : P.splitZeroPart := ⟨y₀.val.toAdd, hMeasure.1 y₀⟩
  have he : δ = P.leviZeroInclusion t * (P.splitZeroExp Y : R.zeroGroup) := ht
  have hinj (l : P.leviGroup.zeroGroup) : Function.Injective (P.nilradicalLangLinear
      (((l⁻¹ * t * l : P.leviGroup.zeroGroup) : P.leviSubgroup) * P.splitPartExp Y)⁻¹) := by
    apply P.injective_nilradicalLangLinear_inv_of_innerType hI
    rw [← P.levi_conj_split l t Y]
    have h := (R.isRegular_conjugate_iff ((l : P.leviSubgroup) : G)⁻¹ (δ : G)).mpr hδ
    rw [inv_inv, he] at h
    exact h
  let := R.t2Space
  let := P.leviGroup.locallyCompactSpace_zeroGroup
  let : MeasurableSpace P.nilradicalSubgroup := borel _
  let : BorelSpace P.nilradicalSubgroup := ⟨rfl⟩
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let μL : Measure P.leviGroup.zeroGroup := Measure.haar
  let μN : Measure P.nilradicalSubgroup := Measure.haar
  obtain ⟨c, _, _, hq⟩ := hMeasure.2 hI 𝔥 ha hs δ hm hδ μ hμ m μL inferInstance μN inferInstance
  exact P.parabolicOrbitalVanishing constantTermXiEstimate hI d f hf hb H hH δ t Y he hinj
    μ m μL μN c hq

/-- The orbital integrals of a square-integrable coefficient vanish at every
regular non-elliptic element of the zero group. -/
theorem squareIntegrableCoefficientSelberg :
    SquareIntegrableCoefficientSelbergStatement.{u,v,w} R :=
  squareIntegrableCoefficientSelberg_of_decay R (squareIntegrableCoefficientDecay R)

end Langlands.RealReductive
