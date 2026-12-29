import Langlands.Endoscopy.Real.ProductRealRotationTraceTransform
import Langlands.Representation.RealReductive.GlobalCharacterSeparation

/-! # Linear independence on a single component of the real group -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}

open Analysis.OperatorIdeals Langlands.Archimedean
open private globalIntegratedOperator from Langlands.Representation.RealReductive.GlobalCharacterProof
open private globalIntegratedOperator_leftTranslate exists_globalIntegratedOperator_ne_zero
  from Langlands.Representation.RealReductive.GlobalCharacterSeparation

/-- The trace on a chosen component as a linear functional on the smooth test space. -/
def traceFunctional (X : F.OrientedClasses.{u,v,w} μ φ) (U : UnitaryLift α X.out.val) (a : ℤˣ) :
    TestFunction R 1 →ₗ[ℂ] ℂ where
  toFun f := orientedTrace X U a f
  map_add' f g := (orientedTrace_spec X U a (f + g)).unique
    ((orientedTrace_spec X U a f).add (orientedTrace_spec X U a g))
  map_smul' c f := by
    apply (orientedTrace_spec X U a (c • f)).unique
    obtain ⟨T,hT,ht,h⟩ := orientedTrace_spec X U a f
    refine ⟨c • T,isTraceClass_smul _ _ hT,?_,fun x => ?_⟩
    · rw [operatorTrace_smul _ _ hT,ht]
      rfl
    · change Integrable (fun g : R.zeroGroup => (c • f.val g) •
        X.out.val.action g (U.action (inr a) x)) μ ∧ _
      constructor
      · simp only [smul_eq_mul,mul_smul]
        exact (h x).1.smul c
      · change c • T x = ∫ g : R.zeroGroup, (c * f.val g) •
          X.out.val.action g (U.action (inr a) x) ∂μ
        simp only [mul_smul,integral_smul,(h x).2]

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥) [μ.IsHaarMeasure]

include hc ht in
/-- Trace separation with fixed, surjective right factors on a full norm-one slice. -/
theorem linearIndependent_of_twistedTrace {ι : Type r} [Fintype ι]
    (π : ι → HilbertRepresentation.{v,w} G)
    (hu : ∀ i, (π i).IsUnitary) (hi : ∀ i, (π i).IsIrreducible)
    (hsep : ∀ i j, i ≠ j → ¬ (π i).IsEquivalent (π j))
    (D : ∀ i, (π i).Space →L[ℂ] (π i).Space) (hd : ∀ i, Function.Surjective (D i))
    (T : ι → TestFunction R 1 →ₗ[ℂ] ℂ)
    (hT : ∀ i f, HasTwistedTraceOn (π i).action R.zeroGroup μ f.val (D i) (T i f)) :
    LinearIndependent ℂ T := by
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : SecondCountableTopology G := R.secondCountableTopology
  let : T2Space G := R.t2Space
  let e := R.fullSliceEquiv (compact_zeroGroup hc ht)
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  let test (f : GlobalTestFunction R) : TestFunction R 1 := ⟨f.val,
    (R.mem_testFunction_of_fullSlice (compact_zeroGroup hc ht)
      (R.lieSplitComponent_eq_bot_of_isCompactCartan ht)).mpr f.property⟩
  let A₀ (i : ι) (f : GlobalTestFunction R) := (globalIntegratedOperator R (π i) ν f).comp (D i)
  have hop (i : ι) (f : GlobalTestFunction R) :
      IsTraceClass (A₀ i f) ∧ operatorTrace (A₀ i f) = T i (test f) := by
    obtain ⟨L,hL,htr,h⟩ := hT i (test f)
    have he : A₀ i f = L := by
      apply ContinuousLinearMap.ext
      intro x
      rw [(h x).2]
      exact e.toHomeomorph.measurableEmbedding.integral_map
        (μ := μ) (fun g : G => f.val g • (π i).action g (D i x))
    rw [he]
    exact ⟨hL,htr⟩
  refine Fintype.linearIndependent_iff.mpr fun c hc₀ i => ?_
  obtain ⟨f,hf⟩ := exists_globalIntegratedOperator_ne_zero R ν (π i) (hi i).1
  have hne : A₀ i f ≠ 0 := by
    intro hz
    apply hf
    ext x
    obtain ⟨y,rfl⟩ := hd i x
    exact DFunLike.congr_fun hz y
  let B (j : ι) := c j • A₀ j f
  have hB (j : ι) : IsTraceClass (B j) := isTraceClass_smul _ _ (hop j f).1
  have htrans (j : ι) (g : G) : operatorTrace (((π j).action g).comp (B j)) =
      c j * T j (test (globalLeftTranslateTest R g f)) := by
    have hh : ((π j).action g).comp (A₀ j f) = A₀ j (globalLeftTranslateTest R g f) := by
      dsimp only [A₀]
      rw [globalIntegratedOperator_leftTranslate]
      rfl
    dsimp only [B]
    rw [ContinuousLinearMap.comp_smul,hh,operatorTrace_smul _ _ (hop j _).1,(hop j _).2]
  have hsum (g : G) : (∑ j, operatorTrace (((π j).action g).comp (B j))) = 0 := by
    simp only [htrans]
    simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply]
      using DFunLike.congr_fun hc₀ (test (globalLeftTranslateTest R g f))
  have hz : B i = 0 := by
    by_contra hn
    obtain ⟨g,hg⟩ := unitaryTraceDetection G (π i).Space (π i).action (hu i) (hi i) (B i) (hB i) hn
    exact hg (HilbertRepresentation.operatorTrace_comp_eq_zero_of_sum_eq_zero π hu hi hsep B hB hsum i g)
  exact (smul_eq_zero.mp hz).resolve_right hne

include hc ht in
theorem traceFunctional_linearIndependent (U : F.RowLifts.{u,v,w} μ φ α) (a : ℤˣ) :
    LinearIndependent ℂ (fun X => traceFunctional X (U X) a) := by
  classical
  apply linearIndependent_iff_finset_linearIndependent.mpr
  intro s₀
  refine linearIndependent_of_twistedTrace (μ := μ) hc ht (fun i : s₀ => i.val.out.val)
    (fun i => (oriented_discreteTerm i.val).unitary (compact_zeroGroup hc ht))
    (fun i => (oriented_discreteTerm i.val).irreducible) ?_ (fun i => (U i.val).action (inr a))
    ?_ _ (fun i f => orientedTrace_spec i.val (U i.val) a f)
  · intro i j hij he
    apply hij
    apply Subtype.ext
    change (F.orientedSetoid μ φ).r i.val.out j.val.out at he
    rwa [← Quotient.eq,Quotient.out_eq,Quotient.out_eq] at he
  · intro i x
    refine ⟨(U i.val).action (inr a)⁻¹ x,?_⟩
    change ((U i.val).action (inr a) * (U i.val).action (inr a)⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl

include hc ht in
theorem exists_orientedTrace_ne_zero (X : F.OrientedClasses.{u,v,w} μ φ)
    (U : UnitaryLift α X.out.val) (a : ℤˣ) : ∃ f, orientedTrace X U a f ≠ 0 := by
  have h : LinearIndependent ℂ (fun _ : Unit => traceFunctional X U a) := by
    refine linearIndependent_of_twistedTrace (μ := μ) hc ht (fun _ => X.out.val)
      (fun _ => (oriented_discreteTerm X).unitary (compact_zeroGroup hc ht))
      (fun _ => (oriented_discreteTerm X).irreducible)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => U.action (inr a))
      ?_ _ (fun _ f => orientedTrace_spec X U a f)
    intro _ x
    refine ⟨U.action (inr a)⁻¹ x,?_⟩
    change (U.action (inr a) * U.action (inr a)⁻¹) x = x
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  by_contra! hz
  exact h.ne_zero () (LinearMap.ext hz)

private theorem interpolate {ι : Type r} [Fintype ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : ι → V →ₗ[ℂ] ℂ} (hT : LinearIndependent ℂ T) : Function.Surjective (LinearMap.pi T) := by
  classical
  rw [← LinearMap.dualMap_injective_iff]
  intro p q he
  let c (i : ι) := p (Pi.single i 1) - q (Pi.single i 1)
  have expand (l : Module.Dual ℂ (ι → ℂ)) (x : ι → ℂ) :
      ∑ i, l (Pi.single i 1) * x i = l x := by
    calc
      _ = ∑ i, l (Pi.single i (x i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm,← smul_eq_mul,← map_smul,← Pi.single_smul,smul_eq_mul,mul_one]
      _ = l x := by rw [← map_sum,Finset.univ_sum_single]
  have diff (x : ι → ℂ) : ∑ i, c i * x i = p x - q x := by
    simp only [c,sub_mul,Finset.sum_sub_distrib,expand]
  have hc : ∀ i, c i = 0 := by
    apply Fintype.linearIndependent_iff.mp hT
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply]
    rw [diff (fun i => T i v)]
    exact sub_eq_zero.mpr (DFunLike.congr_fun he v)
  apply LinearMap.ext
  intro x
  rw [← sub_eq_zero,← diff]
  simp [hc]

include hc ht in
/-- A single test prescribes arbitrary component traces on any finite set of classes. -/
theorem orientedTrace_interpolate (U : F.RowLifts.{u,v,w} μ φ α) (a : ℤˣ)
    (s₀ : Finset (F.OrientedClasses.{u,v,w} μ φ)) (c : s₀ → ℂ) :
    ∃ f, ∀ i : s₀, orientedTrace i.val (U i.val) a f = c i := by
  obtain ⟨f,hf⟩ := interpolate
    ((traceFunctional_linearIndependent hc ht U a).comp (Subtype.val : s₀ → _) Subtype.val_injective) c
  exact ⟨f,fun i => congrFun hf i⟩

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
