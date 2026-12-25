import Langlands.Endoscopy.CoTempered.SignedGLTest
import Langlands.Endoscopy.Classification.SignedTensorProof
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.Representation.Hecke.CornerTransport
import Langlands.Representation.Smooth.Transfer.PullbackProof
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonReflectedHaar

/-! # Rank-one tests for all the signed GL traces -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.SignedGLTest
open Langlands.Endoscopy.Classification HarmonicAnalysis BaseChange Tempered MeasureTheory
open scoped Classical TensorProduct
universe u v w i g r o a

section Block
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

private theorem lineTest (hi : ρ.IsIrreducible) (v : V) (hv : v ≠ 0) :
    ∃ (f : SchwartzBruhat G) (ℓ : Module.Dual ℂ V), ℓ v = 1 ∧
      ∀ x, Hecke.integratedAction μ ρ hρ.1 f x = ℓ x • v := by
  obtain ⟨K, hK, hvK, _⟩ := CharacterSeparation.exists_compactOpen_fixed hρ.1 hρ.1 v v
  let M := fixedVectors ρ K.toSubgroup
  let C := Hecke.HeckeAlgebra.Corner μ K hK
  let : Module C M := Hecke.cornerModule μ ρ hρ.1 K hK
  let : IsScalarTower ℂ C M := Hecke.cornerModule_isScalarTower μ ρ hρ.1 K hK
  let : FiniteDimensional ℂ M := hρ.2 K
  let : IsSimpleModule C M := CompactCoefficientClass.isSimpleModule_fixedVectors μ ρ hρ.1 K hK
    hi (fun h => hv ((Submodule.mem_bot ℂ).mp (h ▸ hvK)))
  let v' : M := ⟨v,hvK⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show v' ≠ 0 from fun h => hv (congrArg Subtype.val h))
  obtain ⟨e, he⟩ := RankOneGraded.exists_forall_eq_smul_of_isSimpleModule (A := C)
    (φ.smulRight v')
  let P := Hecke.fixedProjection μ ρ hρ.1 K hK
  let E := Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK e
  let I := Hecke.HeckeAlgebra.normalizedIndicator μ K hK
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ (E * I), φ.comp P, ?_, fun x => ?_⟩
  · change φ (Hecke.fixedProjection μ ρ hρ.1 K hK v') = 1
    rw [Hecke.fixedProjection_fixed, hφ]
  · change Hecke.heckeAction μ ρ hρ.1 (E * I) x = _
    rw [map_mul, Module.End.mul_apply]
    exact congrArg Subtype.val (he (P x)).symm

private theorem eigenline [Nontrivial V] (T : V ≃ₗ[ℂ] V) (hT : Function.Involutive T) :
    ∃ (v : V) (z : ℂ), v ≠ 0 ∧ z * z = 1 ∧ T v = z • v := by
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  by_cases h : T x + x = 0
  · exact ⟨x, -1, hx, by norm_num, by simpa using eq_neg_of_add_eq_zero_left h⟩
  · exact ⟨T x + x, 1, h, one_mul _, by rw [map_add, hT x, add_comm, one_smul]⟩

private theorem invariantProjection [SecondCountableTopology G] (hi : ρ.IsIrreducible)
    (θ : MulAut G) (hc : Continuous θ) (hθ : Function.Involutive θ)
    (T : V ≃ₗ[ℂ] V) (hT : Function.Involutive T)
    (ht : ∀ y x, T (ρ y x) = ρ (θ y) (T x)) :
    ∃ (f : SchwartzBruhat G) (z : ℂ) (v : V) (ℓ : Module.Dual ℂ V),
      z * z = 1 ∧ (∀ y, f (θ y) = f y) ∧ T v = z • v ∧ ℓ v = 1 ∧
        ∀ x, Hecke.integratedAction μ ρ hρ.1 f x = ℓ x • v := by
  let := CharacterSeparation.nontrivial_of_isIrreducible hi
  obtain ⟨v, z, hv, hz, hvT⟩ := eigenline T hT
  obtain ⟨f, ℓ, hℓ, hf⟩ := lineTest μ ρ hρ hi v hv
  have hinv : ⇑θ.symm = ⇑θ := funext fun x => θ.injective ((θ.apply_symm_apply x).trans (hθ x).symm)
  let e : G ≃ₜ* G := ⟨θ, hc, by change Continuous θ.symm; rw [hinv]; exact hc⟩
  have he := RankinSelberg.measurePreserving_involutive_automorphism e hθ μ
  let g := Hecke.TestFunction.pullback e.toHomeomorph f
  have hg (x) : Hecke.integratedAction μ ρ hρ.1 g x = (z * ℓ (T x)) • v := by
    have hs := isSmooth_comp e.toMonoidHom e.continuous hρ.1
    let A : ρ.IntertwiningMap (ρ.comp e.toMonoidHom) :=
      ⟨T.toLinearMap, fun y => LinearMap.ext (ht y)⟩
    have h := Hecke.integratedAction_intertwiner μ hρ.1 hs A g x
    change T (Hecke.integratedAction μ ρ hρ.1 g x) =
      Hecke.integratedAction μ (ρ.comp e.toMonoidHom) hs
        (Hecke.TestFunction.pullback e.toHomeomorph f) (T x) at h
    rw [Hecke.integratedAction_pullback e μ μ he ρ hρ.1 hs, hf] at h
    rw [← hT (Hecke.integratedAction μ ρ hρ.1 g x), h, map_smul, hvT, smul_smul, mul_comm]
  refine ⟨(2⁻¹ : ℂ) • (f + g), z, v, (2⁻¹ : ℂ) • (ℓ + z • ℓ.comp T.toLinearMap),
    hz, fun y => ?_, hvT, ?_, fun x => ?_⟩
  · change (2⁻¹ : ℂ) * (f (θ y) + f (θ (θ y))) = (2⁻¹ : ℂ) * (f y + f (θ y))
    rw [hθ y, add_comm]
  · change (2⁻¹ : ℂ) * (ℓ v + z * ℓ (T v)) = 1
    rw [hvT, map_smul, hℓ, smul_eq_mul, mul_one, hz]
    norm_num
  · rw [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hf, hg, ← add_smul,
      smul_smul]
    rfl

private theorem rankTrace (f : SchwartzBruhat G) (v : V) (ℓ : Module.Dual ℂ V)
    (hf : ∀ x, Hecke.integratedAction μ ρ hρ.1 f x = ℓ x • v) (A : Module.End ℂ V) :
    twistedDistribution μ ρ hρ A f = ℓ (A v) := by
  rw [twistedDistribution_apply, ← LinearMap.comp_apply (f := ℓ) (g := A),
    ← FiniteRankEnd.trace_rankOne (ℓ.comp A) v]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact hf (A x)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem repeatProjection (f : SchwartzBruhat G) (v : V) (ℓ : Module.Dual ℂ V)
    (hℓ : ℓ v = 1) (hf : ∀ x, Hecke.integratedAction μ ρ hρ.1 f x = ℓ x • v)
    (m : ℕ) (x : V) :
    Hecke.integratedAction μ ρ hρ.1 (convolutionProduct μ fun _ : Fin (m+1) => f) x =
      ℓ x • v := by
  induction m with
  | zero => exact hf x
  | succ m ih =>
    rw [convolutionProduct_succ, Hecke.integratedAction_convolution]
    change Hecke.integratedAction μ ρ hρ.1 f
      (Hecke.integratedAction μ ρ hρ.1 (convolutionProduct μ fun _ : Fin (m+1) => f) x) = _
    rw [ih, map_smul, hf, hℓ, one_smul]

private theorem cycleTrace (f : SchwartzBruhat G) (v : V) (ℓ : Module.Dual ℂ V)
    (hℓ : ℓ v = 1) (hf : ∀ x, Hecke.integratedAction μ ρ hρ.1 f x = ℓ x • v)
    (T : V ≃ₗ[ℂ] V) (z : ℂ) (hv : T v = z • v) (m : ℕ) (e : ZMod 2) :
    twistedDistribution μ ρ hρ (if e = 0 then 1 else T.toLinearMap)
      (convolutionProduct μ fun _ : Fin (m+1) => f) = sign z e := by
  rw [rankTrace μ ρ hρ _ v ℓ (repeatProjection μ ρ hρ f v ℓ hℓ hf m)]
  by_cases he : e = 0 <;> simp [he, sign, hv, hℓ]

end Block

private theorem productTrace {I : Type i} [Fintype I] [DecidableEq I]
    {G : I → Type g} [∀ j, Group (G j)] [∀ j, TopologicalSpace (G j)]
    [∀ j, IsTopologicalGroup (G j)] [∀ j, MeasurableSpace (G j)] [∀ j, BorelSpace (G j)]
    [∀ j, T2Space (G j)] [∀ j, LocallyCompactSpace (G j)] [∀ j, TotallyDisconnectedSpace (G j)]
    [∀ j, SecondCountableTopology (G j)]
    {V : I → Type r} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    (μ : ∀ j, Measure (G j)) [∀ j, (μ j).IsHaarMeasure]
    (ρ : ∀ j, Representation ℂ (G j) (V j)) (hρ : ∀ j, IsAdmissible (ρ j))
    (f : ∀ j, SchwartzBruhat (G j)) (v : ∀ j, V j) (ℓ : ∀ j, Module.Dual ℂ (V j))
    (hℓ : ∀ j, ℓ j (v j) = 1)
    (hf : ∀ j x, Hecke.integratedAction (μ j) (ρ j) (hρ j).1 (f j) x = ℓ j x • v j)
    (A : Module.End ℂ (⨂[ℂ] j, V j)) (z : ℂ)
    (hA : A (PiTensorProduct.tprod ℂ v) = z • PiTensorProduct.tprod ℂ v) :
    twistedDistribution (Measure.pi μ) (FiniteTensor.external ρ)
      (FiniteTensor.isAdmissible_external ρ hρ) A (SchwartzBruhat.piTensor f) = z := by
  let φ : Module.Dual ℂ (⨂[ℂ] j, V j) :=
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap ℓ)
  let t := PiTensorProduct.tprod ℂ v
  have hv : φ t = 1 := by simp [t, φ, hℓ]
  have h : Hecke.integratedAction (Measure.pi μ) (FiniteTensor.external ρ)
      (FiniteTensor.isAdmissible_external ρ hρ).1 (SchwartzBruhat.piTensor f) = φ.smulRight t := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.smulRight_apply]
    rw [integratedAction_external_tprod μ ρ (fun j => (hρ j).1)]
    simp only [hf, φ, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply]
    exact MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ) (fun j => ℓ j (y j)) v
  rw [rankTrace _ _ _ _ t φ (fun x => LinearMap.congr_fun h x)]
  change A t = z • t at hA
  rw [hA, map_smul, hv, smul_eq_mul, mul_one]

private theorem sign_add (z : ℂ) (hz : z * z = 1) (e d : ZMod 2) :
    sign z (e + d) = sign z e * sign z d := by
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h2 e with rfl | rfl <;> rcases h2 d with rfl | rfl <;> simp [sign, h11, hz]

private theorem sign_sum {I : Type*} (s : Finset I) (z : ℂ) (hz : z * z = 1) (e : I → ZMod 2) :
    sign z (∑ j ∈ s, e j) = ∏ j ∈ s, sign z (e j) := by
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert j s hj ih => rw [Finset.sum_insert hj, sign_add z hz, ih, Finset.prod_insert hj]

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} {U : R.linear.Twists p}

private theorem continuous_twist (hl : R.SignedLifts p U) (j : Fin p.t) :
    Continuous (U.θ (p.gl j)) := by
  let w : p.Weyl := ⟨fun _ => 1, Equiv.refl _, fun _ => rfl⟩
  let ι : R.linear.points (p.gl j) → R.linear.tuples p :=
    Pi.mulSingle (M := fun i => R.linear.points (p.gl i)) j
  have hι : Continuous ι := continuous_mulSingle (A := fun i => R.linear.points (p.gl i)) j
  have h : (fun y => ((R.lift p w).act (ι y, 1)).1 j) = ⇑(U.θ (p.gl j)) := by
    funext y
    rw [hl]
    change flipBy (U.θ (p.gl j)) 1 (ι y j) = _
    simp [ι, flipBy]
  rw [← h]
  exact (continuous_apply j).comp ((R.lift p w).act.continuous.comp
    (hι.prodMk continuous_const)).fst

private theorem eigen_entry {L : B.GeneralLinear} (T : L.Twists p) (v : ∀ b, L.factor b)
    (z : B.C.Block → ℂ) {b c : B.C.Block} (h : b = c) (e : ZMod 2)
    (hv : T.T c (v c) = z c • v c) :
    SignedTensor.entry (fun d => ⇑(T.T d)) h e (v b) = sign (z c) e • v c := by
  cases h
  by_cases he : e = 0 <;> simp [SignedTensor.entry, flipBy, sign, he, hv]

private theorem signed_eigen {L : B.GeneralLinear} (T : L.Twists p) (w : p.Weyl)
    (v : ∀ b, L.factor b) (z : B.C.Block → ℂ)
    (hv : ∀ j, T.T (p.gl j) (v (p.gl j)) = z (p.gl j) • v (p.gl j)) :
    T.signed w (⨂ₜ[ℂ] j, v (p.gl j)) =
      (∏ j, sign (z (p.gl j)) (w.flip j)) • (⨂ₜ[ℂ] j, v (p.gl j)) := by
  rw [PacketTable.GeneralLinear.Twists.signed, SignedTensor.action_tprod]
  have h (j : Fin p.t) := eigen_entry T v z (SignedTensor.source w.preserves j) (w.flip j) (hv j)
  simp only [h]
  exact MultilinearMap.map_smul_univ (PiTensorProduct.tprod ℂ)
    (fun j => sign (z (p.gl j)) (w.flip j)) (fun j => v (p.gl j))

set_option maxHeartbeats 1600000 in
private theorem chooseTests (F : R.LeviFactors p) (hl : R.SignedLifts p U)
    (hθ : ∀ j, Function.Involutive (U.θ (p.gl j))) (b : B.C.Block) :
    ∃ (f : SchwartzBruhat (R.linear.points b)) (z : ℂ) (v : R.linear.factor b)
      (ℓ : Module.Dual ℂ (R.linear.factor b)), b ∈ Set.range p.gl →
        z * z = 1 ∧ (∀ y, f (U.θ b y) = f y) ∧ U.T b v = z • v ∧ ℓ v = 1 ∧
        ∀ x, Hecke.integratedAction (R.linear.group (B.C.dim b)).haar
          (R.linear.factor b).representation (R.linear.rep b).property.1 f x = ℓ x • v := by
  by_cases hb : b ∈ Set.range p.gl
  · obtain ⟨j,rfl⟩ := hb
    let := F.countGL j
    obtain ⟨f, z, v, ℓ, h⟩ := invariantProjection (R.linear.group (B.C.dim (p.gl j))).haar
      (R.linear.factor (p.gl j)).representation (R.linear.rep (p.gl j)).property
      (R.linear.rep (p.gl j)).val.exists_eq.choose_spec.1 (U.θ (p.gl j))
      (continuous_twist hl j) (hθ j) (U.T (p.gl j)) (U.square j) (U.intertwine j)
    exact ⟨f,z,v,ℓ,fun _ => h⟩
  · exact ⟨0,0,0,0,fun h => (hb h).elim⟩

end Langlands.Endoscopy.CoTempered.SignedGLTest

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis BaseChange SignedGLTest
open scoped Classical TensorProduct

set_option maxHeartbeats 2400000 in
theorem signedGLTest : SignedGLTestStatement := by
  intro W _ _ K B D R x p F U hl hθ
  choose f z v ℓ h using chooseTests F hl hθ
  have hb (j : Fin p.t) := h (p.gl j) (Set.mem_range_self j)
  have hs (j : Fin p.t) (m : ℕ) (e : ZMod 2) :
      single U f (p.gl j) m e = sign (z (p.gl j)) e :=
    cycleTrace (R.linear.group (B.C.dim (p.gl j))).haar
      (R.linear.factor (p.gl j)).representation (R.linear.rep (p.gl j)).property
      (f (p.gl j)) (v (p.gl j)) (ℓ (p.gl j)) (hb j).2.2.2.1 (hb j).2.2.2.2
      (U.T (p.gl j)) (z (p.gl j)) (hb j).2.2.1 m e
  refine ⟨f,z,fun j => ⟨(hb j).1, (hb j).2.1, hs j⟩, fun w => ?_⟩
  let := F.countGL
  have ht : F.glTrace U w (tensor p f) = ∏ j, sign (z (p.gl j)) (w.flip j) :=
    productTrace (fun j => (R.linear.group (B.C.dim (p.gl j))).haar)
      (fun j => (R.linear.factor (p.gl j)).representation)
      (fun j => (R.linear.rep (p.gl j)).property) (fun j => f (p.gl j))
      (fun j => v (p.gl j)) (fun j => ℓ (p.gl j)) (fun j => (hb j).2.2.2.1)
      (fun j => (hb j).2.2.2.2) (U.signed w).toLinearMap _
      (signed_eigen U w v z (fun j => (hb j).2.2.1))
  refine ⟨?_, ht, fun C hc he => ?_⟩
  · rw [ht]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hz : z (p.gl j) ≠ 0 := fun h0 => by simpa [h0] using (hb j).1
    unfold sign
    split <;> simp [hz]
  · rw [ht, ← C.pos.prod_comp (fun j => sign (z (p.gl j)) (w.flip j)), Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro j _
    rw [hs, he j, sign_sum _ _ (hb (C.pos ⟨j,0⟩)).1]
    exact Finset.prod_congr rfl fun k _ => by rw [hc j k]

end Langlands.Endoscopy.CoTempered
