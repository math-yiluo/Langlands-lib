import Langlands.Global.AdelicBlockLocalTensorSlice
import Langlands.Representation.Unramified.SeparatedBlockHecke
import Langlands.Global.Factors.CuspidalSupportInducedReduction
import Langlands.Global.Factors.CuspidalPairFiniteLayer
import Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetClosure
import Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable

/-! # Spherical convolution on twisted adelic cuspidal sections -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096

namespace Langlands.Global.GeneralLinearResidual
open MeasureTheory Filter Automorphic AdelicBlockParabolic PrimitiveAdelicHeight
open AdelicBlockScalarSections CuspidalPairFunctionalEquation CompletionPadic
open CuspidalPairEisenstein.Oneplace CuspidalPairEisenstein.ArchimedeanJacquet
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.GeneralLinear Langlands.Correspondence
open Langlands.Unramified Langlands.Unramified.UnramifiedTwistHecke Langlands.Hecke
open scoped TensorProduct

attribute [local instance] subquotientRationalGroup subquotientContinuousGroup
  subquotientSmoothGroup subquotientFormGroup subquotientStableGroup subquotientRealizationGroup
  padicCategoryLocalSpaceAddCommGroup

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a b : ℕ} (d : Fin b → ℕ)
  (hd : ∑ i, (d i + 1) = a + 1) {S : ∀ i, CuspidalOperatorRealization F (d i)}
  {φ : AdelicGL F (a + 1) → ℂ}
local notation "N" => (a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "T" => datumRealizations d hd S

theorem eventually_datumSection_spherical (hφ : IsCuspidalDatumSection d hd S φ) :
    ∀ᶠ v in cofinite, ∀ (k : sphericalSubgroup (padicField v) a) g,
      φ (g * adelicAt F N v k.val) = φ g := by
  obtain ⟨J, hJ⟩ := hφ.2.1
  obtain ⟨U, hU⟩ := exists_localInclusion_mem J
  filter_upwards [U.eventually_cofinite_notMem] with v hv k g
  have hk : k.val ∈ (FiniteAdelicGL.localIntegral F N v).toSubgroup := by
    rw [FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v a]
    exact k.property
  exact hJ ⟨_, hU v hv k.val hk⟩ g

variable (v : FinitePlace F)
local notation "L" => FiniteLocalGL F N v
local notation "R" => FiniteCompletion F v
local notation "D" => padicField v
local notation "ι" => adelicAt F N v
local notation "K" => sphericalSubgroup D a

/-- The transformation laws for a scalar weight with prescribed unramified
Levi character at a finite place. -/
def IsBlockHeckeWeight (z : Fin b → ℂˣ) (w : AdelicGL F N → ℂ) : Prop :=
  (∀ (k : K) g, w (g * ι k.val) = w g) ∧
  (∀ (p : Full F B) g, w (p.val * g) = w p.val * w g) ∧
  ∀ q : (B).parabolic R, w (ι q.val) =
    (blockUnramifiedCharacter D B z ((B).leviProjection R q) : ℂ)

variable {z : Fin b → ℂˣ} {w : AdelicGL F (a + 1) → ℂ}

omit [CompactSpace (AdeleQuotient F)] in
theorem IsBlockHeckeWeight.translate (hw : IsBlockHeckeWeight d hd v z w)
    (p : Full F B) (k : standardCompact F N) (hk : comp F N v k.val = 1)
    (q : (B).parabolic R) (x : L) :
    w (p.val * k.val * ι (q.val * x)) =
      (blockUnramifiedCharacter D B z ((B).leviProjection R q) : ℂ) * w (p.val * k.val * ι x) := by
  let t := AdelicBlockParabolic.ofFinite F B (FiniteParametrizedBlockInduction.localParabolicInclusion F B v q)
  have he : ι q.val = t.val := rfl
  rw [adelicAt_mul, mul_assoc p.val, mul_assoc p.val, hw.2.1, hw.2.1,
    ← mul_assoc k.val, (commute_adelicAt v hk q.val).eq, mul_assoc, he, hw.2.1,
    ← he, hw.2.2, mul_left_comm]

variable
  (P : ∀ i, CuspidalSpectralPresentation.{0,0} (S i))
  (hP : ∀ i, HasIrreducibleAdmissibleComponents (P i))

include hP in
private theorem datum_separating :
    HasSeparatingIntertwiners ((B).blockTensor (fun i => (T i).localRepresentation v))
      ((B).blockTensor (fun i => ((P i).localComponent v).representation)) := by
  let M := fun i => (P i).localMultiplicityTail v
  let : ∀ i : Fin b, AddCommGroup (M i) := fun i =>
    inferInstanceAs (AddCommGroup ((P i).localMultiplicityTail v))
  let : ∀ i : Fin b, Module ℂ (M i) := fun i =>
    inferInstanceAs (Module ℂ ((P i).localMultiplicityTail v))
  exact separating_blockTensor_of_multiplicity D d hd (M := M)
    (fun i => (S i).realization.localRepresentation v)
    (fun i => ((P i).localComponent v).padicObject (hP i v).1 (hP i v).2)
    (fun i => (P i).localMultiplicityEquiv (hP i) v)

private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    TopologicalSpace (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopology n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    IsTopologicalGroup (FiniteLocalGL F n p) :=
  (padicField p).canonicalGeneralLinearTopologicalGroup n
private local instance (p : Langlands.Global.FinitePlace F) (n : ℕ) :
    MeasurableSpace (FiniteLocalGL F n p) := borel _

private theorem weight_smul {V : Type*} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] V)
    (c t r : ℂ) (u : V) : (t * r) • c • A u = c • t • A (r • u) := by
  rw [smul_comm (t * r) c, mul_smul, map_smul]

private theorem weight_eval {V : Type*} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] ℂ)
    (r : ℂ) (u : V) (x : ℂ) (h : A u = x) : A (r • u) = x * r := by
  rw [map_smul, h, smul_eq_mul, mul_comm]

include hP in
/-- Convolution of a weighted adelic section at a spherical place, with the
spectrum computed from the actual presentations of the cuspidal blocks. -/
theorem IsBlockHeckeWeight.standard_integral (hw : IsBlockHeckeWeight d hd v z w)
    (hφ : IsCuspidalDatumSection d hd S φ)
    (hkφ : ∀ (k : K) g, φ (g * ι k.val) = φ g) (hv : ∀ i, v ∉ (P i).exceptional)
    (g : AdelicGL F N) (i : Fin (a + 2)) :
    (∫ y : L, standardHeckeElement D a i y * (φ (g * ι y) * w (g * ι y)) ∂sphericalHaar D a) =
      standardHeckeScalar D (twistedBlockSpectrum d hd z
        (fun j => (P j).spectralSystem.eigenvalues v (hv j))) i * (φ g * w g) := by
  obtain ⟨p, k, x, hk, rfl⟩ := exists_parabolic_compact_local F B v g
  let ψ : RealizedSections F B T := ⟨φ, hφ.mem_realizedSections⟩
  let ρ := (B).blockTensor (fun j => (T j).localRepresentation v)
  let f := fun y : L => w (p.val * k.val * ι y) • localTensorSlice F B T v ψ k y
  have hf (q : (B).parabolic R) (y : L) :
      f (q.val * y) = twistedSectionAction D B ρ z q (f y) := by
    refine (congrArg₂ (fun (c : ℂ) (u : ⨂[ℂ] j, (T j).Space) => c • u)
      (IsBlockHeckeWeight.translate d hd v hw p k hk q y)
      (localTensorSlice_covariant F B T v ψ k hk q y)).trans ?_
    let m := (B).leviProjection R q
    let c : ℂ := (D).canonicalTopologicalData.parabolicHalfModulus B q
    let t : ℂ := blockUnramifiedCharacter D B z m
    let r := w (p.val * k.val * ι y)
    let u := localTensorSlice F B T v ψ k y
    change (t * r) • c • ρ m u = c • t • ρ m (r • u)
    exact weight_smul (ρ m) c t r u
  have hfK (l : K) (y : L) : f (y * l.val) = f y := by
    refine congrArg₂ (fun (c : ℂ) (u : ⨂[ℂ] j, (T j).Space) => c • u) ?_
      (localTensorSlice_mul F B T v ψ k l.val (hkφ l) y)
    rw [adelicAt_mul, ← mul_assoc, hw.1 l]
  have he (y : L) : parabolicTensorEvaluation F B T p (f y) =
      φ (p.val * k.val * ι y) * w (p.val * k.val * ι y) := by
    exact weight_eval (parabolicTensorEvaluation F B T p) _ _ _
      (parabolicTensorEvaluation_localTensorSlice F B T v ψ k p y)
  have h := standard_integral_twistedSection D d hd ρ
    (fun j => ((P j).localComponent v).padicObject (hP j v).1 (hP j v).2)
    (fun j => (P j).spectralSystem.eigenvalues v (hv j))
    (fun j => hasSphericalSpectrum_padicObject (P j) (hP j) v (hv j))
    (datum_separating d hd v P hP) z f hf hfK x (parabolicTensorEvaluation F B T p) i
  simp only [he, adelicAt_mul, ← mul_assoc (p.val * k.val)] at h
  exact h

end Langlands.Global.GeneralLinearResidual
