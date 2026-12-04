import Langlands.Global.AdelicSplitComponentConeWeight
import Langlands.Global.AdelicSplitCentreHeightCoordinates
import Langlands.Global.AdelicStandardLeviCentralLift
import Langlands.Global.AdelicAdjunctionIwasawaMeasure

/-! # The integrand of `I_Q` in the coordinates `G(𝔸) = U_Q(𝔸) M_Q(𝔸) K`

Let `R ⊆ Q` be standard parabolic subgroups, `φ`, `ψ` functions on `U_Q(𝔸) M_Q(F) \ G(𝔸)` on
which the split centre `A_Q` of `M_Q(𝔸)` acts by `a ↦ a^x`, `a ↦ a^{x'}`. The module computes the
integrand `F` of the `R`-term of Lapid's integral `I_Q(φ, ψ, τ̂_Q, T, ω)` (Lapid 2011, §5.2,
p.320) in the canonical standard parabolic family:

* under the central points `z(y)` of `G(𝔸)`: `F(z(y) g) = E(y) F(g)` with the central factor
  `E` (`twistedPairingIntegrand_centralPoint_mul`);
* at the points `m k`, `m ∈ M_Q(𝔸)`, `k ∈ K`:
  `δ_Q(m)⁻¹ F(m k) θ(Y_G(m k)) / E(Y_G(m k)) = Θ(Y(m)) · m^{−(x + x̄')} κ(m, k)`, where `κ` is the
  kernel of the Levi pairing, `Y_G` are the central coordinates, `Y(m) ∈ ℝ^n` the coordinates of
  `H_Q(m)` and `Θ` the cone weight (`inverseModulus_mul_twistedPairingIntegrand_eq`);
* the function `m ↦ m^{−(x + x̄')} κ(m, g)` is invariant under the positive points of the split
  component of `M_Q` (`parameterPower_mul_leviPairingKernel_positivePointMap_mul`).

These are the pointwise identities behind the factorization of `I_Q` through the Levi integral,
Lapid 2011, §7 (p.324). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Module TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

/-- `u^x · conj(u^{x'}) · e^o = e^{⟨x + x̄', L⟩ + o}` for a point `u` of `P(𝔸)` with logarithm
`L`. -/
theorem parameterPower_mul_conj_mul_cexp {F : Type} [Field F] [NumberField F]
    {P : GroupScheme (Spec (CommRingCat.of F))} (x x' : ComplexCharacterParameter F P)
    (u : AdelicGroupPoints F P) (L : RealCharacterDual F P) (hlog : characterLog F P u = L)
    (o : ℂ) :
    parameterPower F P x u * (starRingEnd ℂ) (parameterPower F P x' u) * Complex.exp o =
      Complex.exp (complexParameterPairing F P (x + parameterConj F P x') L + o) := by
  rw [StandardParabolicFamily.conj_parameterPower]
  unfold parameterPower
  rw [hlog, ← Complex.exp_add, ← Complex.exp_add, map_add, LinearMap.add_apply]

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  PositiveRealTorus ArthurParabolicSpaces SplitCentreCoordinates
  Langlands.Automorphic.GroupSchemeFunctions
open InducedInnerProductIntegrable (parameterPower_mul parameterPower_add parameterPower_zero)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν
local notation "Δf" => simpleFinset ν hG hi
local notation "Points" => AdelicGroupPoints F G
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S
set_option quotPrecheck false in
local notation "M[" S "]" => (𝓕).M ((𝓕).finsetIndex S)
set_option quotPrecheck false in
local notation "ι[" S "]" => ((𝓕).l ((𝓕).finsetIndex S) ≫ (𝓕).p ((𝓕).finsetIndex S))

variable {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {a₀ : A₀.toGrp ⟶ G}
  (ha₀ : IsSplitComponent a₀) (f₀ : A₀ ⟶ T) [Mono (CommGroupScheme.groupHom f₀).hom.hom.left]
  (hf₀ : CommGroupScheme.groupHom f₀ ≫ i = a₀)
  {m n : ℕ} (b : Basis (Fin m) ℝ (relativeCentralDirections i))
  {I₀ : Type} [Fintype I₀] (e₀ : A₀.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I₀)

/-! ### Central points -/

/-- The vectors `∑_r y_r b_r` lie in `𝔞_G`. -/
theorem sum_smul_basis_mem_rootAnnihilator (y : Fin m → ℝ) :
    ∑ r, y r • (b r : V T) ∈ rootAnnihilator T Δ := by
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
  have hbr : (b r : V T) ∈ relativeCentralDirections i := (b r).2
  exact (mem_rootAnnihilator _ _).mpr fun α hα =>
    (mem_relativeCentralDirections i _).mp hbr α
      (simpleRelativeRoots_subset_relativeRoots i ν hα)

include hK hρ in
/-- **Central points in the split centre of `M_Q(𝔸)`.** The central point `z(y)` of `G(𝔸)` is
the image of a point `a` of the split centre `A_Q` of `M_Q(𝔸)` with
`H_Q(a) = (∑_r y_r b_r)_Q` and `a^{ρ_Q} = 1`. -/
theorem exists_canonical_lift_centralPoint (SQ : Finset Roots) (y : Fin m → ℝ) :
    ∃ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ],
      map F M[SQ] G ι[SQ] a = centralPoint hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ y ∧
      characterLog F ((𝓕).P Q[SQ]) (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) =
        toCharacterDual F i ν (Q[SQ]).val (∑ r, y r • (b r : V T)) ∧
      parameterPower F ((𝓕).P Q[SQ]) (halfModulusParameter F ((𝓕).P Q[SQ]))
        (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) = 1 := by
  obtain ⟨a, ha, haz, hρa⟩ := (𝓕).exists_canonical_lift_of_central Q[SQ]
    (centralPoint_mem_canonicalSubgroup hG hi ha₀ f₀ hf₀ b e₀ y)
  refine ⟨a, ha, haz, ?_, hρa⟩
  have haz' : map F ((𝓕).P Q[SQ]) G ((𝓕).p Q[SQ])
      (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) =
      centralPoint hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ y :=
    (InducedInnerProductIntegrable.map_comp_apply ((𝓕).l Q[SQ]) ((𝓕).p Q[SQ]) a).symm.trans haz
  rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ Q[SQ], haz',
    height_centralPoint hG hi hK hρ ha₀ f₀ hf₀ b e₀ y]

include hK hρ ha₀ f₀ hf₀ e₀ in
/-- **The half modulus is trivial on `𝔞_G`.** `e^{⟨ρ_Q, w_Q⟩} = 1` for `w = ∑_r y_r b_r`. -/
theorem cexp_halfModulus_central (SQ : Finset Roots) (y : Fin m → ℝ) :
    Complex.exp (complexParameterPairing F ((𝓕).P Q[SQ]) (halfModulusParameter F ((𝓕).P Q[SQ]))
      (toCharacterDual F i ν (Q[SQ]).val (∑ r, y r • (b r : V T)))) = 1 := by
  obtain ⟨a, -, -, hlog, hρa⟩ :=
    exists_canonical_lift_centralPoint hG hi hν hK hρ ha₀ f₀ hf₀ b e₀ SQ y
  rw [← hlog]
  exact hρa

/-- **The integrand of `I_Q` under the central points.** Let `φ`, `ψ` be continuous functions
on `U_Q(𝔸) M_Q(F) \ G(𝔸)` on which the split centre `A_Q` of `M_Q(𝔸)` acts by `a ↦ a^x`,
`a ↦ a^{x'}`. Then the integrand `F` of the `R`-term of `I_Q` satisfies
`F(z(y) g) = E(y) F(g)` for the central points `z(y)` of `G(𝔸)`, with
`E(y) = e^{⟨x + x̄', w_Q⟩ + ω(w)}`, `w = ∑_r y_r c_r`. -/
theorem twistedPairingIntegrand_centralPoint_mul {SR SQ : Finset Roots} (hRQ : SR ⊆ SQ)
    (hSQ : SQ ⊆ Δf) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      φ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      ψ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x' (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * ψ g)
    {c : Fin m → V T} (hbc : ∀ r, (b r : V T) = c r) (y : Fin m → ℝ) (g : Points) :
    twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ
        (centralPoint hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ y * g) =
      centralFactor (Q[SQ]).val x x' ω c y *
        twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ g := by
  obtain rfl : c = fun r => (b r : V T) := funext fun r => (hbc r).symm
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  obtain ⟨a, ha, haz, hlog, -⟩ :=
    exists_canonical_lift_centralPoint hG hi hν hK hρ ha₀ f₀ hf₀ b e₀ SQ y
  have hv := sum_smul_basis_mem_rootAnnihilator (ν := ν) b y
  have hH := height_centralPoint_mul hG hi hK hρ ha₀ f₀ hf₀ b e₀ y g
  have h₁ := relativeTruncation_canonical_mul_family hG hi hν D hK hρ hRQ hSQ Tp hφc hφinv ha
    (hφx a ha) g
  have h₂ := relativeTruncation_canonical_mul_family hG hi hν D hK hρ hRQ hSQ Tp hψc hψinv ha
    (hψx a ha) g
  rw [haz] at h₁ h₂
  rw [twistedPairingIntegrand_mul_of_height_add hG hi hν D hK hρ hRQ hSQΔ Tp ω φ ψ hv hH h₁ h₂]
  congr 1
  exact parameterPower_mul_conj_mul_cexp x x' _ _ hlog _

/-! ### The split component of `M_Q` -/

/-- **Invariance under the positive points of the split component of `M_Q`.** For `φ`, `ψ` as
in `twistedPairingIntegrand_centralPoint_mul`, a positive point `b'` of the split component of
`M_Q`, `m ∈ M_Q(𝔸)` and `g ∈ G(𝔸)`, the product `m^{−(x + x̄')} κ(m, g)` of the central exponent
and the kernel of the Levi pairing has the same value at `b' m` and at `m`. -/
theorem parameterPower_mul_leviPairingKernel_positivePointMap_mul {SR SQ : Finset Roots}
    (hRQ : SR ⊆ SQ) (hSQ : SQ ⊆ Δf) (Tp : V T) (ω : V T →ₗ[ℝ] ℂ) {φ ψ : Points → ℂ}
    (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) φ)
    (hψinv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F ((𝓕).p Q[SQ])
      ((𝓕).iU Q[SQ]) ((𝓕).l Q[SQ])) ψ)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ]))
    (hφx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      φ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * φ g)
    (hψx : ∀ a ∈ RestrictionSplitCentre.canonicalSubgroup F M[SQ], ∀ g : Points,
      ψ (map F M[SQ] G ι[SQ] a * g) =
        parameterPower F ((𝓕).P Q[SQ]) x' (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) a) * ψ g)
    (b' : intrinsicSubgroup F ((𝓕).A Q[SQ])) (mm : AdelicGroupPoints F M[SQ]) (g : Points) :
    parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
          (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
            (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b' * mm)) *
        leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ
          (map F M[SQ] G ι[SQ] (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b' * mm)) g =
      parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
          (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm) *
        leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (map F M[SQ] G ι[SQ] mm) g := by
  have hSQΔ : (SQ : Set Roots) ⊆ Δ := fun β hβ => (mem_simpleFinset hG hi).mp (hSQ hβ)
  have ha : positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b' ∈
      RestrictionSplitCentre.canonicalSubgroup F M[SQ] := by
    rw [← RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup
      ((𝓕).isCompatible Q[SQ]).splitComponent]
    exact ⟨b'.val, b'.property, rfl⟩
  obtain ⟨v, hv, hH⟩ := exists_height_canonical_mul_family hG hi hν hK hρ hSQ ha
  have h₁ := relativeTruncation_canonical_mul_family hG hi hν D hK hρ hRQ hSQ Tp hφc hφinv ha
    (hφx _ ha) (map F M[SQ] G ι[SQ] mm * g)
  have h₂ := relativeTruncation_canonical_mul_family hG hi hν D hK hρ hRQ hSQ Tp hψc hψinv ha
    (hψx _ ha) (map F M[SQ] G ι[SQ] mm * g)
  rw [← mul_assoc] at h₁ h₂
  have hone : parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
        (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
          (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b')) *
      (parameterPower F ((𝓕).P Q[SQ]) x (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
          (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b')) *
        parameterPower F ((𝓕).P Q[SQ]) (parameterConj F ((𝓕).P Q[SQ]) x')
          (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ])
            (positivePointMap F M[SQ] ((𝓕).A Q[SQ]) ((𝓕).a Q[SQ]) b'))) = 1 := by
    rw [← parameterPower_add, ← parameterPower_add, neg_add_cancel, parameterPower_zero]
  have key : ∀ A B C D' K' : ℂ, A * (C * D') = 1 → A * B * (C * D' * K') = B * K' := by
    intro A B C D' K' h
    linear_combination (B * K') * h
  rw [map_mul, map_mul, leviPairingKernel_mul_of_height_add hG hi hν D hK hρ hRQ hSQΔ Tp ω φ ψ hv
    (hH _) h₁ h₂, parameterPower_mul, StandardParabolicFamily.conj_parameterPower]
  exact key _ _ _ _ _ hone

/-! ### The splitting at `m k` -/

variable (hres : Function.Injective (characterRestrict a₀))
  [(characterRestrict a₀).range.FiniteIndex]

/-- **The integrand of `I_Q` at `m k`.** For `m ∈ M_Q(𝔸)` and `k ∈ K`,
`δ_Q(m)⁻¹ · F(m k) · θ(Y_G(m k)) / E(Y_G(m k)) = Θ(Y(m)) · (m^{−(x + x̄')} κ(m, k))`: `F` is the
integrand of the `R`-term of `I_Q`, `Y_G` the central coordinates, `E` the central factor,
`Y(m) ∈ ℝ^n` the coordinates of `H_Q(m)`, `Θ` the cone weight and `κ` the kernel of the Levi
pairing. -/
theorem inverseModulus_mul_twistedPairingIntegrand_eq {SQ : Finset Roots} (SR : Finset Roots)
    (hSQ : SQ ⊆ Δf) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((𝓕).P Q[SQ]))
    {c : Fin m → V T} (hc : LinearIndependent ℝ c)
    (hspan : Submodule.span ℝ (Set.range c) =
      rootAnnihilator T ((Δf : Finset Roots) : Set Roots))
    (hbc : ∀ r, (b r : V T) = c r)
    (x x' : ComplexCharacterParameter F ((𝓕).P Q[SQ])) (ω : V T →ₗ[ℝ] ℂ) (Tp : V T)
    (φ ψ : Points → ℂ) (θ : (Fin m → ℝ) → ℂ)
    (mm : AdelicGroupPoints F M[SQ]) {k : Points} (hk : k ∈ K) :
    (ParabolicIwasawaMeasure.inverseModulus ((𝓕).l Q[SQ]) mm : ℂ) *
        (twistedPairingIntegrand hG hi D hK hρ SR SQ Tp ω φ ψ (map F M[SQ] G ι[SQ] mm * k) *
          (θ (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres
              (map F M[SQ] G ι[SQ] mm * k)) /
            centralFactor (Q[SQ]).val x x' ω c
              (centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres
                (map F M[SQ] G ι[SQ] mm * k)))) =
      coneWeight hG hi hν D hSQ (Q[SQ]).val (finsetIndex_val_eq hG hi hν hSQ) e hc hspan x x' ω
          Tp θ (parameterCoordinates F ((𝓕).P Q[SQ]) e (characterLog F ((𝓕).P Q[SQ])
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm))) *
        (parameterPower F ((𝓕).P Q[SQ]) (-(x + parameterConj F ((𝓕).P Q[SQ]) x'))
            (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm) *
          leviPairingKernel hG hi D hK hρ SR SQ Tp ω φ ψ (map F M[SQ] G ι[SQ] mm) k) := by
  have hHk : height hi hK hρ (map F M[SQ] G ι[SQ] mm * k) =
      height hi hK hρ (map F M[SQ] G ι[SQ] mm) := by
    simp only [height, hK.height_mul_right _ hk]
  generalize hyv : centralCoordinate hG ha₀ hi.isSplitSubtorus.1 f₀ hf₀ b e₀ hres
    (map F M[SQ] G ι[SQ] mm * k) = yv
  have hsum : ∑ r, yv r • c r = ∑ r, yv r • (b r : V T) :=
    Finset.sum_congr rfl fun r _ => by rw [hbc]
  have hy : ∑ r, yv r • c r = ArthurRelative.levelProjection hG hi ν D
      ((Δf : Finset Roots) : Set Roots) (height hi hK hρ (map F M[SQ] G ι[SQ] mm)) := by
    have h := levelProjection_height_eq_sum_centralCoordinate hG hi hν D hK hρ ha₀ f₀ hf₀ b e₀
      hres (map F M[SQ] G ι[SQ] mm * k)
    rw [hHk, hyv] at h
    rw [coe_simpleFinset hG hi, h, hsum]
  have hρ' : Complex.exp (complexParameterPairing F ((𝓕).P Q[SQ])
      (halfModulusParameter F ((𝓕).P Q[SQ]))
      (toCharacterDual F i ν (Q[SQ]).val (∑ r, yv r • c r))) = 1 := by
    rw [hsum]
    exact cexp_halfModulus_central hG hi hν hK hρ ha₀ f₀ hf₀ b e₀ SQ yv
  have hlog : characterLog F ((𝓕).P Q[SQ]) (map F M[SQ] ((𝓕).P Q[SQ]) ((𝓕).l Q[SQ]) mm) =
      toCharacterDual F i ν (Q[SQ]).val (height hi hK hρ (map F M[SQ] G ι[SQ] mm)) := by
    rw [characterLog_eq_toCharacterDual_height hG hi hν hK hρ Q[SQ],
      ← InducedInnerProductIntegrable.map_comp_apply]
  rw [← mul_assoc, ParabolicIwasawaMeasure.ofReal_inverseModulus,
    twistedPairingIntegrand_mul_compact hG hi D hK hρ SR SQ Tp ω φ ψ _ hk]
  unfold parameterPower
  rw [hlog]
  exact coneWeight_splitting hG hi hν D hSQ (Q[SQ]).val (finsetIndex_val_eq hG hi hν hSQ) e hc
    hspan x x' ω Tp (height hi hK hρ (map F M[SQ] G ι[SQ] mm)) yv hy hρ' θ _

end Langlands.Global.ArthurTruncation
