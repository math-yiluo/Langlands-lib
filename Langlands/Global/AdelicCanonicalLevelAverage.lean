import Langlands.Global.AdelicCanonicalContinuousL2
import Langlands.Global.AdelicCanonicalL2ContinuousRepresentative
import Langlands.Global.AdelicGroupPolish
import Langlands.Representation.Unitary.CompactIsometricAverage

/-! # Compact subgroup averaging on the canonical automorphic quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj InnerProductSpace

set_option maxHeartbeats 650000

namespace Langlands.Global.RestrictionSplitCentre

open NumberField Langlands.GroupScheme Langlands.Analysis

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "X" => CanonicalQuotient F G
local notation "μ" => canonicalMeasure F G
local notation "Γ" => canonicalRationalSubgroup F G
local notation "A" => AdelicGroupPoints F G
local notation "H" => Lp ℂ 2 μ

open LeftCosetSpace

variable [CompactSpace (CanonicalQuotient F G)]

/-- Right translation as a bounded action on continuous functions on the compact
canonical quotient, with the supremum norm. -/
def canonicalContinuousRightAction : A →* (C(X, ℂ) →L[ℂ] C(X, ℂ)) where
  toFun g := ContinuousMap.compCLM ℂ ℂ (rightTranslateHomeomorph Γ g)
  map_one' := ContinuousLinearMap.ext fun f => ContinuousMap.ext fun q =>
    congrArg f (rightTranslate_one Γ q)
  map_mul' g h := ContinuousLinearMap.ext fun f => ContinuousMap.ext fun q =>
    congrArg f (rightTranslate_mul Γ g h q).symm

@[simp] theorem canonicalContinuousRightAction_apply (g : A) (f : C(X, ℂ)) (q : X) :
    canonicalContinuousRightAction (G := G) g f q = f (rightTranslate Γ g q) :=
  rfl

theorem norm_canonicalContinuousRightAction (g : A) (f : C(X, ℂ)) :
    ‖canonicalContinuousRightAction (G := G) g f‖ = ‖f‖ := by
  apply le_antisymm
  · exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
      (fun q => f.norm_coe_le_norm (rightTranslate Γ g q))
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro q
    obtain ⟨p, rfl⟩ := (rightTranslateHomeomorph Γ g).surjective q
    exact (canonicalContinuousRightAction (G := G) g f).norm_coe_le_norm p

theorem continuous_canonicalContinuousRightAction (f : C(X, ℂ)) :
    Continuous (fun g : A => canonicalContinuousRightAction (G := G) g f) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : A × X => f (MulOpposite.op p.1 • p.2))
  exact f.continuous.comp ((MulOpposite.continuous_op.comp continuous_fst).smul continuous_snd)

variable (hG : IsConnectedReductive G)

local notation "R₂" => canonicalL2BoundedRightAction hG
local notation "R₀" => canonicalContinuousRightAction (G := G)
local notation "B" => canonicalContinuousToL2 hG

theorem canonicalContinuousToL2_intertwines (g : A) (f : C(X, ℂ)) :
    B (R₀ g f) = R₂ g (B f) :=
  canonicalContinuousToL2_rightTranslate hG g f

/-- On a closed invariant subspace of the canonical \(L^2\), vectors with
continuous representatives are dense in the subspace fixed by a compact level. -/
theorem exists_canonicalL2ContinuousRepresentative_close_at_level
    (K : Subgroup A) (hK : IsCompact (K : Set A)) (V : Submodule ℂ H)
    (hV : IsClosed (V : Set H)) (hVinvariant : ∀ g : A, ∀ v ∈ V, R₂ g v ∈ V)
    (v : H) (hv : v ∈ V) (hfix : ∀ k : K, R₂ k v = v) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : C(X, ℂ), B f ∈ V ∧ (∀ k : K, R₀ k f = f) ∧ ‖B f - v‖ ≤ ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set A)
  letI : MeasurableSpace K := borel K
  letI : BorelSpace K := ⟨rfl⟩
  let π := (R₂).comp K.subtype
  let σ := (R₀).comp K.subtype
  have hπnorm (k : K) (w : H) : ‖π k w‖ = ‖w‖ := norm_canonicalL2RightAction hG k w
  have hπcont (w : H) : Continuous (fun k : K => π k w) :=
    (continuous_canonicalL2RightAction_orbit hG w).comp continuous_subtype_val
  have hσnorm (k : K) (f : C(X, ℂ)) : ‖σ k f‖ = ‖f‖ :=
    norm_canonicalContinuousRightAction (F := F) (G := G) (k : A) f
  have hσcont (f : C(X, ℂ)) : Continuous (fun k : K => σ k f) :=
    (continuous_canonicalContinuousRightAction (F := F) (G := G) f).comp continuous_subtype_val
  let P₂ := compactIsometricAverage K π hπnorm hπcont
  let P₀ := compactIsometricAverage K σ hσnorm hσcont
  obtain ⟨w, hw, hwclose, f, hfinv, hwrep⟩ :=
    exists_canonicalL2ContinuousRepresentative_close hG V hV hVinvariant v hv ε hε
  let f' : C(X, ℂ) :=
    ⟨lift Γ f (fun a => hfinv a a.property), continuous_lift Γ f _ f.continuous⟩
  have hw' : B f' = w := by
    apply Lp.ext
    refine (coeFn_canonicalContinuousToL2 hG f').trans ?_
    exact (hwrep.trans (Filter.Eventually.of_forall fun q => by
      change f q.out = f' q
      conv_rhs => rw [← Quotient.out_eq q]
      rfl)).symm
  have havg : B (P₀ f') = P₂ w := by
    rw [← hw']
    exact compactIsometricAverage_intertwiner K σ hσnorm hσcont π hπnorm hπcont B
      (fun k z => canonicalContinuousToL2_intertwines hG k z) f'
  refine ⟨P₀ f', ?_, fun k => compactIsometricAverage_fixed K σ hσnorm hσcont k f', ?_⟩
  · rw [havg]
    change compactIsometricAverage K π hπnorm hπcont w ∈ V
    rw [compactIsometricAverage_apply]
    exact (V.restrictScalars ℝ).convex.integral_mem hV
      (Filter.Eventually.of_forall fun k => hVinvariant k w hw)
      (compactIsometricOrbit_integrable K π hπnorm hπcont w)
  · rw [havg]
    have hPv : P₂ v = v := compactIsometricAverage_eq_self K π hπnorm hπcont v hfix
    rw [← hPv, ← map_sub]
    exact (P₂.le_opNorm _).trans ((mul_le_mul_of_nonneg_right
      (norm_compactIsometricAverage_le K π hπnorm hπcont) (norm_nonneg _)).trans
      (by rw [one_mul]; exact hwclose))

end Langlands.Global.RestrictionSplitCentre
