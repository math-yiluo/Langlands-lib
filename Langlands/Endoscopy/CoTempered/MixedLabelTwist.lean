import Langlands.Endoscopy.CoTempered.MixedArtinLabel
import Langlands.Endoscopy.GLNormalizationProof
import Langlands.Endoscopy.Parameter.LocalWDOperationsProof
import Langlands.Correspondence.AssemblyTwist
import Langlands.Correspondence.AssemblyLTwistedSupercuspidal
import Langlands.LocalField.Normalization.SpectralCharacter

/-! # Real powers in the Artin multisegment label -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence PadicField.TopologicalData
open WeilDeligneRepresentation
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- Real powers of the Artin norm on the common closure. -/
def artinPower (F : PadicField.{u} p) (E : Extension F) (s : ℝ) : weilSubgroup F E →ₜ* ℂˣ :=
  let ν := artinNorm F E
  { toFun w := Units.mk0 ((ν.norm w ^ s : ℝ) : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (ν.positive w) s).ne')
    map_one' := by apply Units.ext; simp
    map_mul' x y := by
      apply Units.ext
      simp [Real.mul_rpow (ν.positive x).le (ν.positive y).le]
    continuous_toFun := by
      have hc : Continuous fun w => ((ν.norm w ^ s : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp
          (ν.norm.continuous.rpow_const fun w => Or.inl (ν.positive w).ne')
      exact Units.continuous_iff.mpr ⟨hc,hc.inv₀ fun w =>
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (ν.positive w) s).ne'⟩ }

section Local
variable (K : PadicField.{u} p)
local instance fieldTopology : TopologicalSpace K.Carrier := K.canonicalTopologicalData.topology
local instance matrixTopology (n : ℕ) : TopologicalSpace (GeneralLinear n K.Carrier) :=
  K.canonicalGeneralLinearTopology n

private theorem spectral_real (s : ℝ) (x : K.Carrierˣ) :
    (K.canonicalTopologicalData.normalizedAbsPowerCharacter s x : ℂ) =
      (((K.canonicalTopologicalData.normalizedAbs (x : K.Carrier) : ℝ) ^ s : ℝ) : ℂ) := by
  rw [normalizedAbsPowerCharacter_apply, Real.rpow_def_of_pos
    (K.canonicalTopologicalData.normalizedAbs_pos x.ne_zero), Complex.ofReal_exp,
    Complex.ofReal_mul, mul_comm]

private theorem det_real (s : ℝ) (n : ℕ) :
    (K.canonicalTopologicalData.normalizedAbsPowerCharacter s).toMonoidHom.comp
      (GeneralLinear.determinant : GeneralLinear n K.Carrier →* K.Carrierˣ) =
        K.canonicalTopologicalData.determinantPowerCharacter n s := by
  ext g
  rw [coe_realPowerCharacter, determinantNorm_coe]
  exact spectral_real K s _

/-- Real-power transport of a block sum, including multiplicities. -/
theorem BlockLabel.twist {c₀ : SupercuspidalMap.{u,t,max u l} K}
    {e : ReciprocityCandidate K} (ht : SupercuspidalTwistCompatibility K e c₀)
    {n : ℕ+} {D D' : WeilDeligneClass.{u,t} K n}
    {M : K.canonicalTopologicalData.Multisegment.{max u l,u}} (h : BlockLabel c₀ D M) (s : ℝ)
    (hd : ParameterRelations.IsTwistOf (Correspondence.weilCharacter K e
      (K.canonicalTopologicalData.normalizedAbsPowerCharacter s)) D D') :
    BlockLabel c₀ D' (M.twist s) := by
  obtain ⟨r,d,m,σ,hσ,rfl⟩ := h
  refine ⟨r,d,m,_,AssemblyTwist.isBlockSum_twist K e _ σ m hσ hd,?_⟩
  rw [← AssemblyTwist.multisegmentOf_twist K c₀ e ht]
  unfold Multisegment.twist
  apply congrArg (fun f => (multisegmentOf K c₀ σ m).map f)
  funext Δ
  simp only [det_real, Segment.twist, CuspidalDatum.twist, supercuspidalClassRealPowerTwist]

private theorem artinWD_twist {n : ℕ} (hn : 0 < n)
    (φ : LRep nonarchimedean (localWeilGroup K) n) (χ : localWeilGroup K →ₜ* ℂˣ) :
    ParameterRelations.IsTwistOf χ.toMonoidHom⁻¹
      (artinWD.{u,t} K hn φ) (artinWD K hn (twistL χ φ)) := by
  have h : parameterForget K (localWDClass.{u,t} K ⟨n,hn⟩ (lClassOf (twistL χ φ))) =
      twistClass χ.toMonoidHom (parameterForget K (localWDClass K ⟨n,hn⟩ (lClassOf φ))) :=
    localWDClass_twist K ⟨n,hn⟩ χ (lClassOf φ)
  change parameterForget K (GLNormalization.parameterDual K _) =
    twistClass _ (parameterForget K (GLNormalization.parameterDual K _))
  erw [GLNormalization.parameterForget_dual, GLNormalization.parameterForget_dual, h,
    GLNormalization.dualClass_twistClass]

end Local

private theorem artinPower_reciprocity {e : ReciprocityCandidate (E.asPadicField (p := p))}
    (he : IsGeometricReciprocity _ e) (s : ℝ) :
    ((artinPower F E s).comp ⟨(standaloneWeilEquiv F E).toMonoidHom,
      (standaloneWeilEquiv F E).continuous⟩).toMonoidHom⁻¹ =
    Correspondence.weilCharacter _ e ((fieldData F E).normalizedAbsPowerCharacter s) := by
  let K := E.asPadicField (p := p)
  apply MonoidHom.ext
  intro w
  apply Units.ext
  let x := RankOne.reciprocityUnits K e w
  have hn : ((artinNorm F E).norm (standaloneWeilEquiv F E w))⁻¹ =
      (K.canonicalTopologicalData.normalizedAbs (x : K.Carrier) : ℝ) := by
    apply Complex.ofReal_injective
    rw [← localNormCharacter_eq_normalizedAbs K he w, ← standaloneWeilEquiv_normCharacter F E]
    erw [geometricNorm_spec]
    exact congrArg Complex.ofReal (map_inv (artinNorm F E).norm _).symm
  change (((((artinNorm F E).norm (standaloneWeilEquiv F E w)) ^ s : ℝ) : ℂ))⁻¹ =
    (K.canonicalTopologicalData.normalizedAbsPowerCharacter s x : ℂ)
  rw [spectral_real, ← hn, Real.inv_rpow (artinNorm F E |>.positive _).le, Complex.ofReal_inv]

/-- The two inversions from reciprocity and duality cancel. -/
theorem artinLabel_twist (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))
    (h₀ : IsSupercuspidalCorrespondence _ c₀) {n : ℕ} (hn : 0 < n)
    (φ : LRep nonarchimedean (weilSubgroup F E) n) (s : ℝ) :
    artinLabel c₀ (twistL (artinPower F E s) φ) = (artinLabel c₀ φ).twist s := by
  obtain ⟨e,he,_,_,ht,_⟩ := h₀.2.2
  apply (artinLabel_spec c₀ _ hn).unique
  apply BlockLabel.twist _ ht (artinLabel_spec c₀ _ hn)
  erw [← artinPower_reciprocity he s]
  exact artinWD_twist _ hn (changeWeil (standaloneWeilEquiv F E) φ) _

end Langlands.Endoscopy.CoTempered.MixedOperators
