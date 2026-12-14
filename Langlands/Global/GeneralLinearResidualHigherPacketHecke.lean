import Langlands.Global.GeneralLinearResidualHigherPacketPairing

/-! # Hecke differences of higher cuspidal datum packets -/

noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearGroupPoints
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairPoles (IsTrivialOnSplitCentre)


variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Q₁" => NormOneRationalQuotient F G
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Hecke
open CompletionPadic (padicField)
local notation "A" => AdelicGroupPoints F G
local notation "N" => (a + 1)
variable {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)

/-- The incomplete Eisenstein series on the ambient group of adelic points. -/
def datumPacketOnGroup (ψ : AdelicGL F (a + 1) → ℂ) (h : (Fin b → ℝ) → ℂ) (g : A) : ℂ :=
  cuspidalDatumPacket d hd ψ h (adelicHomeomorph F N g)

variable {S : ∀ i, CuspidalOperatorRealization F (d i)} {ψ : AdelicGL F (a + 1) → ℂ}
  {h h' : (Fin b → ℝ) → ℂ}

theorem datumPacketOnGroup_invariant (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hψ : IsCuspidalDatumSection d hd S ψ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h) :
    IsLeftInvariantUnder F G (canonicalSubgroup F G ⊔ AdelicGroupPoints.rationalSubgroup F G)
      (datumPacketOnGroup F a d hd ψ h) := by
  obtain ⟨f, z, _, _, hf, ⟨u, hu, _⟩, _⟩ :=
    generalLinearCuspidalDatumPacketUnfolding F a b d hd S hS ψ h hψ hh hs
  intro c hc g
  let Γ := PositiveRealTorus.positiveRationalSubgroup F G (canonicalTorus F G) (canonicalComponent F G)
  have hc' : c ∈ Γ := by
    rw [canonicalSubgroup_eq_imageSubgroup] at hc
    exact hc
  unfold datumPacketOnGroup
  rw [← hf, ← hf, ← hu, evaluate_continuousGeneralLinearEquiv_at_point,
    evaluate_continuousGeneralLinearEquiv_at_point]
  exact congrArg u (LeftCosetSpace.mk_subgroup_mul Γ ⟨c, hc'⟩ g)

/-- If the adjoint sum has eigenvalue `conj c`, the pairing annihilates
any packet equal to the corresponding translate sum minus `c` times the
initial packet. The translates here are taken before projection to norm one. -/
theorem datumProfilePairing_difference_zero (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hψ : IsCuspidalDatumSection d hd S ψ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (hh' : ContDiff ℝ (⊤ : ℕ∞) h') (hs' : HasCompactSupport h')
    {Idx : Type} (s : Finset Idx) (w : Idx → ℂ) (u : Idx → A) (c : ℂ) (y : H)
    (hy : ∑ i ∈ s, conj (w i) • normOneL2RightTranslate hGL (canonicalNormOneProjection hGL (u i))⁻¹
      (canonicalNormOnePullback hGL y) = conj c • canonicalNormOnePullback hGL y)
    (he : ∀ g, datumPacketOnGroup F a d hd ψ h' g =
      finiteRightTranslateSum s w u (datumPacketOnGroup F a d hd ψ h) g -
        c * datumPacketOnGroup F a d hd ψ h g) :
    datumProfilePairing F a d hd ψ y h' = 0 := by
  have hi := datumPacketOnGroup_invariant F a d hd hS hψ hh hs
  let f := datumPacketOnGroup F a d hd ψ h
  have hf : IsLeftInvariantUnder F G (AdelicGroupPoints.rationalSubgroup F G) f :=
    fun x hx => hi x ((le_sup_right : AdelicGroupPoints.rationalSubgroup F G ≤ _) hx)
  have hpt (g : A) (i : Idx) : f (g * (canonicalNormOneProjection hGL (u i)).val) = f (g * u i) := by
    obtain ⟨z, hz⟩ := exists_canonicalSubgroup_mul_projection hGL (u i)
    conv_rhs => rw [hz, ← mul_assoc, (Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G z.property) g),
      mul_assoc]
    exact (hi z.val ((le_sup_left : canonicalSubgroup F G ≤ _) z.property) _).symm
  have hm := memLp_datumPacketOnQuotient F a d hd hS hψ hh hs
  have hm' := memLp_datumPacketOnQuotient F a d hd hS hψ hh' hs'
  let U := hm.toLp _
  let Z := hm'.toLp _
  let v := fun i => canonicalNormOneProjection hGL (u i)
  have hU : ⇑U =ᵐ[dG] normOneRationalRestriction f := hm.coeFn_toLp
  have hZ : ⇑Z =ᵐ[dG] datumPacketOnQuotient F a d hd ψ h' := hm'.coeFn_toLp
  have hz : ⇑Z =ᵐ[dG] fun q : Q₁ => finiteRightTranslateSum s w (fun i => (v i).val) f q.out.val -
      c * f q.out.val := by
    refine hZ.trans (Filter.Eventually.of_forall fun q => ?_)
    refine (he q.out.val).trans ?_
    simp only [finiteRightTranslateSum, v, hpt]
    rfl
  rw [datumProfilePairing_eq_inner F a d hd hZ,
    normOneL2RightTranslate_difference_eq hGL s w v c U Z hf hU hz]
  exact inner_normOneL2RightTranslate_difference hGL s w v c _ U hy

private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopology n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    MeasurableSpace (FiniteLocalGL F n p) := borel _
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    BorelSpace (FiniteLocalGL F n p) := ⟨rfl⟩
private local instance (p : Langlands.Global.FinitePlace F) (r : ℕ) :
    (sphericalHaar (padicField p) r).IsHaarMeasure := sphericalHaar_isHaar (padicField p) r

variable (v : Langlands.Global.FinitePlace F)
local notation "L" => FiniteLocalGL F N v
local notation "k" => padicField v
local notation "ins" => MonoidHom.comp (ofPlace F G (Sum.inr v))
    (MulEquiv.toMonoidHom (MulEquiv.symm (GroupScheme.GeneralLinear.affinePointsEquiv (Fin N)
      (CommRingCat.of F) (placeCompletion F (Sum.inr v)))))

/-- The equation on the ambient group tested against any finite sampling
of the standard Hecke operator. -/
def IsDatumPacketHeckeDifference (α : Eigenvalues N) (j : Fin (a + 2))
    (ψ : AdelicGL F (a + 1) → ℂ) (h h' : (Fin b → ℝ) → ℂ) : Prop :=
  ∀ T : FiniteActionSamples L, IsCornerSampling (standardHeckeElement k a j) T →
    ∀ g, datumPacketOnGroup F a d hd ψ h' g =
      finiteRightTranslateSum Finset.univ T.coefficients (fun i => (ins) (T.points i))
        (datumPacketOnGroup F a d hd ψ h) g - standardHeckeScalar k α j * datumPacketOnGroup F a d hd ψ h g

set_option maxHeartbeats 4500000 in
/-- The standard Hecke scalars on the summand give annihilators of its
profile pairing for every number of blocks. -/
theorem datumProfilePairing_heckeDifference_zero (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    (hψ : IsCuspidalDatumSection d hd S ψ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hs : HasCompactSupport h)
    (hh' : ContDiff ℝ (⊤ : ℕ∞) h') (hs' : HasCompactSupport h')
    {α : Eigenvalues N} {y : H} (hy : HasStandardHeckeScalars v y α) {j : Fin (a + 2)}
    (he : IsDatumPacketHeckeDifference F a d hd v α j ψ h h') :
    datumProfilePairing F a d hd ψ y h' = 0 := by
  obtain ⟨x, rfl, hx⟩ := hy
  have hex := exists_canonicalHeckeSamples a v x j (standardHeckeScalar k α j) (hx j)
  refine hex.elim fun T hT => ?_
  exact datumProfilePairing_difference_zero F a d hd hS hψ hh hs hh' hs' Finset.univ T.coefficients
    (fun i => (ins) (T.points i)) (standardHeckeScalar k α j) x.val.val hT.2 (he T hT.1)

end Langlands.Global.GeneralLinearResidual
