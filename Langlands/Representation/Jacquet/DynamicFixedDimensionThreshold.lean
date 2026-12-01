import Langlands.Representation.Jacquet.DynamicCasselmanConstantTerm
import Langlands.Representation.Jacquet.FixedDimensionRayAsymptotics

/-! # A fixed-dimension threshold for constant terms along dynamic parabolic subgroups

For a cocharacter `χ`, a unit `t` with `tⁿ → 0` and an admissible representation `ρ` of `G(F)`,
the constant-term identity `δ_U(χ(t)^r)^{-1/2} f(χ(t)^r) = f_P(χ(t)^r)` holds for every `r ≥ d`
and every function `f` in the span of the coefficients of `ρ` built from vectors and smooth
functionals fixed by a good compact open subgroup `K` of the Casselman data of `P = P(χ)`, where
`d` bounds the dimension of the `K`-fixed vectors. Here `δ_U` is the modulus of the radical
`U = U(χ)(F)` (`dynamicParabolicModulus`) and `f_P` is the constant term along the powers of
`χ(t)` (`dynamicConstantTerm`). The threshold depends only on `K` and `d`, not on `ρ` or `f`
(Waldspurger, Proposition I.4.3).
-/

noncomputable section

universe u uV

open CategoryTheory AlgebraicGeometry Topology Filter
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Jacquet

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]

local instance dynamicThresholdIsAffine : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
local instance dynamicThresholdTopology : TopologicalSpace (RationalPoint F G.X) :=
  rationalPointTopology F G.X
local instance dynamicThresholdT2Field : T2Space F := BruhatTits.localField_t2Space F
local instance dynamicThresholdTopologicalGroup : IsTopologicalGroup (RationalPoint F G.X) :=
  rationalPoint_isTopologicalGroup F G
local instance dynamicThresholdLocallyCompact : LocallyCompactSpace (RationalPoint F G.X) :=
  rationalPoint_locallyCompactSpace F G
local instance dynamicThresholdNonarchimedean : NonarchimedeanGroup (RationalPoint F G.X) :=
  Aubert.General.RationalPointFamily.affineRationalPoint_nonarchimedeanGroup G

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

include ht in
/-- Every coefficient `x ↦ ℓ(ρ(x) v)` of an admissible representation has a constant term along
the powers of `χ(t)`. -/
theorem hasDynamicConstantTerm_coefficient (ρ : Representation ℂ (RationalPoint F G.X) V)
    (hρ : IsAdmissible ρ) (ℓ : SmoothDual ρ) (v : V) :
    HasDynamicConstantTerm χ t (fun x => smoothDualPairing ρ ℓ (ρ x v)) := by
  let D := dynamicCasselmanPairingData χ t ht
  have hA : D.Admits ρ hρ.1 := dynamicCasselmanPairingData_admits χ t ht ρ hρ
  obtain ⟨b, hb⟩ := D.exists_isStablePairing hA
  have hbasis : HasIwahoriContractionBasis D.Nbar D.M D.N :=
    (hasOppositeIwahoriContractionBasis_cocharPoint χ t ht).hasIwahoriContractionBasis
  obtain ⟨B, hB, hfB⟩ := hb.exists_admissible_coefficientConstantTerm hA
    (dynamicParabolicModulus χ) (isOpen_ker_dynamicParabolicModulus χ) hρ hbasis ℓ v
  exact ⟨_, HarishChandraSchwartz.isRightFinite_of_mem_coefficientFunctionSpace hB _
    (dynamicCocharSubgroup_central χ t) hfB,
    isDynamicConstantTerm_coefficientConstantTerm χ t ht ρ hρ hb ℓ v⟩

include ht in
/-- **A dimension threshold for one fixed coefficient** (Waldspurger, Proposition I.4.3, along
the powers of `χ(t)`). Let `K` be a good compact open subgroup of the Casselman data of the
dynamic parabolic `P(χ)` and let `d` bound the dimension of the `K`-fixed vectors of an
admissible `ρ`. For `v` and `ℓ` fixed by `K` and `f(x) = ℓ(ρ(x) v)`,
`δ_U(χ(t)^r)^{-1/2} f(χ(t)^r) = f_P(χ(t)^r)` for every `r ≥ d`. -/
theorem dynamicConstantTerm_coefficient_pow_of_finrank_le
    (ρ : Representation ℂ (RationalPoint F G.X) V) (hρ : IsAdmissible ρ)
    (K : OpenSubgroup (RationalPoint F G.X)) (hK : (dynamicCasselmanPairingData χ t ht).Good K)
    {d : ℕ} (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) ≤ d)
    {v : V} (hv : v ∈ fixedVectors ρ K.toSubgroup)
    {ℓ : SmoothDual ρ} (hℓ : ℓ ∈ fixedVectors (smoothContragredient ρ) K.toSubgroup)
    {r : ℕ} (hr : d ≤ r) :
    (dynamicHalfModulus χ (dynamicCocharPoint χ t ^ r))⁻¹ *
        smoothDualPairing ρ ℓ
          (ρ ((dynamicCocharPoint χ t ^ r : dynamicLeviPoints χ) : RationalPoint F G.X) v) =
      dynamicConstantTerm χ t (fun x => smoothDualPairing ρ ℓ (ρ x v))
        (dynamicCocharPoint χ t ^ r) := by
  let D := dynamicCasselmanPairingData χ t ht
  have hA : D.Admits ρ hρ.1 := dynamicCasselmanPairingData_admits χ t ht ρ hρ
  obtain ⟨b, hb⟩ := D.exists_isStablePairing hA
  have hbasis : HasIwahoriContractionBasis D.Nbar D.M D.N :=
    (hasOppositeIwahoriContractionBasis_cocharPoint χ t ht).hasIwahoriContractionBasis
  obtain ⟨B, hB, hfB⟩ := hb.exists_admissible_coefficientConstantTerm hA
    (dynamicParabolicModulus χ) (isOpen_ker_dynamicParabolicModulus χ) hρ hbasis ℓ v
  have hct : dynamicConstantTerm χ t (fun x => smoothDualPairing ρ ℓ (ρ x v)) =
      D.coefficientConstantTerm ρ b (dynamicParabolicModulus χ) ℓ v :=
    dynamicConstantTerm_eq χ t
      (HarishChandraSchwartz.isRightFinite_of_mem_coefficientFunctionSpace hB _
        (dynamicCocharSubgroup_central χ t) hfB)
      (isDynamicConstantTerm_coefficientConstantTerm χ t ht ρ hρ hb ℓ v)
  have := hρ.2 K
  have hm : ((dynamicCocharPoint χ t : dynamicLeviPoints χ) : RationalPoint F G.X) = D.g⁻¹ :=
    (dynamicCasselmanPairingData_g_inv χ t ht).symm
  have h := hb.normalized_pow_asymptotics_of_finrank_le hA (dynamicParabolicModulus χ)
    (dynamicCocharPoint χ t) hm K hK hd hv hℓ hr
  rw [hct]
  have hne := dynamicHalfModulus_ne_zero χ (dynamicCocharPoint χ t ^ r)
  refine (congrArg (fun z => (dynamicHalfModulus χ (dynamicCocharPoint χ t ^ r))⁻¹ * z) h).trans ?_
  exact inv_mul_cancel_left₀ hne _

include ht in
/-- **A dimension threshold for the span of the fixed coefficients.** Let `K` be a good compact
open subgroup of the Casselman data of `P(χ)` and `d` a bound for the dimension of the
`K`-fixed vectors of an admissible `ρ`. Every function `f` in the span of the coefficients
`x ↦ ℓ(ρ(x) v)` with `v` and `ℓ` fixed by `K` has a constant term along the powers of `χ(t)`,
and `δ_U(χ(t)^r)^{-1/2} f(χ(t)^r) = f_P(χ(t)^r)` for every `r ≥ d`. -/
theorem dynamicConstantTerm_pow_of_mem_span_fixedCoefficients
    (ρ : Representation ℂ (RationalPoint F G.X) V) (hρ : IsAdmissible ρ)
    (K : OpenSubgroup (RationalPoint F G.X)) (hK : (dynamicCasselmanPairingData χ t ht).Good K)
    {d : ℕ} (hd : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) ≤ d)
    {f : RationalPoint F G.X → ℂ}
    (hf : f ∈ Submodule.span ℂ {φ : RationalPoint F G.X → ℂ |
      ∃ v ∈ fixedVectors ρ K.toSubgroup, ∃ ℓ ∈ fixedVectors (smoothContragredient ρ) K.toSubgroup,
        φ = fun x => smoothDualPairing ρ ℓ (ρ x v)}) :
    HasDynamicConstantTerm χ t f ∧ ∀ r : ℕ, d ≤ r →
      (dynamicHalfModulus χ (dynamicCocharPoint χ t ^ r))⁻¹ *
          f ((dynamicCocharPoint χ t ^ r : dynamicLeviPoints χ) : RationalPoint F G.X) =
        dynamicConstantTerm χ t f (dynamicCocharPoint χ t ^ r) := by
  induction hf using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨v, hv, ℓ, hℓ, rfl⟩ := hφ
    exact ⟨hasDynamicConstantTerm_coefficient χ t ht ρ hρ ℓ v,
      fun r hr => dynamicConstantTerm_coefficient_pow_of_finrank_le χ t ht ρ hρ K hK hd hv hℓ hr⟩
  | zero =>
    have h0 : HasDynamicConstantTerm χ t (0 : RationalPoint F G.X → ℂ) :=
      ⟨0, HarishChandraSchwartz.isRightFinite_zero _, isDynamicConstantTerm_zero χ t⟩
    refine ⟨h0, fun r _ => ?_⟩
    have e : dynamicConstantTerm χ t (0 : RationalPoint F G.X → ℂ) = 0 :=
      dynamicConstantTerm_eq χ t (HarishChandraSchwartz.isRightFinite_zero _)
        (isDynamicConstantTerm_zero χ t)
    rw [e]
    simp
  | add f₁ f₂ _ _ h₁ h₂ =>
    refine ⟨⟨_, (h₁.1.isRightFinite χ t).add (h₂.1.isRightFinite χ t),
      (h₁.1.isDynamicConstantTerm χ t).add χ t (h₂.1.isDynamicConstantTerm χ t)⟩,
      fun r hr => ?_⟩
    rw [dynamicConstantTerm_add χ t h₁.1 h₂.1, Pi.add_apply, Pi.add_apply, mul_add,
      h₁.2 r hr, h₂.2 r hr]
  | smul c f _ h =>
    refine ⟨⟨_, (h.1.isRightFinite χ t).smul c, (h.1.isDynamicConstantTerm χ t).smul χ t c⟩,
      fun r hr => ?_⟩
    rw [dynamicConstantTerm_smul χ t h.1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm, h.2 r hr]

end Langlands.Jacquet
