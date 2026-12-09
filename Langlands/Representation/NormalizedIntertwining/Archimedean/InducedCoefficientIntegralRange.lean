import Langlands.Representation.Archimedean.RealInductionStagesFamily
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedCoefficientCompactRange
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactSeparation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviSliceTestRecovery
import Langlands.Representation.NormalizedIntertwining.Archimedean.SliceIntegralMajorant

/-! # Preservation of block coefficient images by a slice integral -/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean.LeviTensor

open Langlands.GeneralLinear Langlands.Archimedean Langlands.CompactRepresentativeWeights
open FiniteVectors

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {s : Fin B.length → ℂ}
  {V : ∀ i : Fin B.length, Submodule ℂ (GeneralLinear (B.size i) F → ℂ)}

local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R
local notation "GL" => Langlands.GeneralLinear

private theorem mem_leviSpan_permuted
    (σ : Equiv.Perm (Fin B.length)) {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan V) :
    (fun m => φ ((Equiv.piCongrLeft' (fun i => GL (B.size i) F) σ).symm m)) ∈
      leviSpan (B := permutedShape B σ) (fun i => V (σ⁻¹ i)) := by
  let e : B.Levi F ≃ (permutedShape B σ).Levi F :=
    Equiv.piCongrLeft' (fun i => GL (B.size i) F) σ
  let L : (B.Levi F → ℂ) →ₗ[ℂ] ((permutedShape B σ).Levi F → ℂ) :=
    LinearMap.funLeft ℂ ℂ e.symm
  have hL : leviSpan V ≤ (leviSpan (B := permutedShape B σ) (fun i => V (σ⁻¹ i))).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨v, rfl⟩
    have hprod : L (prodFun fun i => (v i).val) =
        prodFun (B := permutedShape B σ) (fun i => (v (σ⁻¹ i)).val) := by
      funext y
      obtain ⟨m, rfl⟩ := e.surjective y
      change prodFun (fun i => (v i).val) (e.symm (e m)) = _
      rw [Equiv.symm_apply_apply]
      change (∏ i, (v i).val (m i)) = ∏ i, (v (σ⁻¹ i)).val (m (σ⁻¹ i))
      exact (σ.symm.prod_comp (fun i => (v i).val (m i))).symm
    change L (prodFun fun i => (v i).val) ∈ leviSpan (B := permutedShape B σ) (fun i => V (σ⁻¹ i))
    rw [hprod]
    exact prodFun_mem_leviSpan fun i => (v (σ⁻¹ i)).2
  exact hL hφ

private theorem continuous_slice_one {A : BlockShape N} (t : Fin A.length → ℂ)
    {h : GL N F → ℂ} (hh : Continuous h) : Continuous (slice A t h 1) := by
  let e (m : A.Levi F) : GL N F × A.Levi F := (1, m)
  have he : Continuous e := continuous_const.prodMk continuous_id
  let k (p : GL N F × A.Levi F) := slice A t h p.1 p.2
  have hk : Continuous k := continuous_slice_eval (B := A) t hh
  have heq : k ∘ e = slice A t h 1 := funext fun _ => rfl
  rw [← heq]
  exact hk.comp he

/-- The unitary matrices have a countable topology base, transported from the
compact subgroup of the general linear group. -/
theorem secondCountableTopology_unitaryMatrices (n : ℕ) :
    SecondCountableTopology (K[n, F]) := by
  let e : (K[n, F] : Type) ≃ₜ unitaryCompact F n := {
    toFun := fun q => ⟨Unitary.toUnits q, q.2⟩
    invFun := compactToUnitary
    left_inv := fun _ => Subtype.ext rfl
    right_inv := fun q => Subtype.ext (toUnits_compactToUnitary q)
    continuous_toFun := continuous_unitary_toUnits.subtype_mk _
    continuous_invFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _ }
  let : SecondCountableTopology (unitaryCompact F n) := secondCountableTopology_unitaryCompact n
  exact e.isInducing.secondCountableTopology

section CompactTest

variable [∀ n, MeasurableSpace (K[n, F])] [∀ n, BorelSpace (K[n, F])]
  (ν : ∀ i, Measure (K[B.size i, F]))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 130000 in
private theorem slice_mem_of_permutedCompactTests
    (σ : Equiv.Perm (Fin B.length))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, (ν i).IsOpenPosMeasure]
    {h : GL N F → ℂ} (hh : Continuous h)
    (hhK : h ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (GL N F)) (unitaryCompact F N))
    (hW : ∀ c : ∀ i, C(K[B.size i, F], ℂ), (∀ i, IsFiniteVector leftRegular (c i)) →
      (fun m => leviCompactTest ν c (fun n =>
        slice (permutedShape B σ) (permutedParameter σ s) h 1 (fun i => n (σ⁻¹ i))) m 1) ∈
        leviSpan V) :
    slice (permutedShape B σ) (permutedParameter σ s) h 1 ∈
      leviSpan (B := permutedShape B σ) (fun i => V (σ⁻¹ i)) := by
  let Q := LeviUnitary F B
  let : ∀ i : Fin B.length, CompactSpace (K[B.size i, F]) := fun _ => compactSpace_unitaryMatrices
  let e : B.Levi F ≃ (permutedShape B σ).Levi F :=
    Equiv.piCongrLeft' (fun i => GL (B.size i) F) σ
  let j (q : Q) : (permutedShape B σ).Levi F := fun i => Unitary.toUnits (q (σ⁻¹ i))
  let φ := slice (permutedShape B σ) (permutedParameter σ s) h 1
  have hc : Continuous φ := continuous_slice_one (A := permutedShape B σ)
    (permutedParameter σ s) hh
  have hj : Continuous j := continuous_pi fun i =>
    continuous_unitary_toUnits.comp (continuous_apply (σ⁻¹ i))
  have hj₀ : j 1 = 1 := by
    funext i
    exact map_one (Unitary.toUnits : K[B.size (σ⁻¹ i), F] →* GL (B.size (σ⁻¹ i)) F)
  have hjK (q : Q) (i : Fin B.length) : j q i ∈ unitaryCompact F ((permutedShape B σ).size i) :=
    (q (σ⁻¹ i)).2
  let Tests := {w : ∀ i, C(K[B.size i, F], ℂ) // ∀ i, IsFiniteVector leftRegular (w i)}
  have hInt (w : Tests) (u : C(Q, ℂ)) :
      Integrable (fun q => compactProductWeight w.1 q * u q) (Measure.pi ν) :=
    ((compactProductWeight w.1).continuous.mul u.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let test (w : Tests) : C(Q, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun u => ∫ q, compactProductWeight w.1 q * u q ∂(Measure.pi ν)
    map_add' := by
      intro u v
      simp only [ContinuousMap.add_apply, mul_add, integral_add (hInt w u) (hInt w v)]
    map_smul' := by
      intro z u
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (compactProductWeight w.1 _),
        integral_const_mul, RingHom.id_apply] }
  have hsep (u : C(Q, ℂ)) (hu : ∀ w, test w u = 0) : u = 0 := by
    ext q
    exact eq_zero_of_integral_compactProductWeight ν u (fun w hw => hu ⟨w, hw⟩) q
  refine slice_mem_of_separating_tests (B := permutedShape B σ) (f := h) (I := Tests)
    (1 : Q) j hj hj₀ hjK test hsep (permutedParameter σ s) hhK hc
    (leviSpan (B := permutedShape B σ) (fun i => V (σ⁻¹ i))) ?_
  intro w
  let A (m : B.Levi F) := leviCompactTest ν w.1 (fun n => φ (e n)) m 1
  have heq : (fun y => test w (leviCompactSection j hj φ hc y)) =
      fun y => A (e.symm y) := by
    funext y
    obtain ⟨m, rfl⟩ := e.surjective y
    rw [Equiv.symm_apply_apply]
    simp only [A, leviCompactTest, mul_one]
    rfl
  change (fun y => test w (leviCompactSection j hj φ hc y)) ∈
    leviSpan (B := permutedShape B σ) (fun i => V (σ⁻¹ i))
  rw [heq]
  exact mem_leviSpan_permuted σ (φ := A) (hW w.1 w.2)

variable [BorelSpace (LeviUnitary F B)]
  {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [SFinite μ]

omit [∀ n, BorelSpace (K[n, F])] in
private theorem compactTest_integral
    [∀ i, IsFiniteMeasure (ν i)]
    (c : ∀ i, C(K[B.size i, F], ℂ)) {ψ : X → B.Levi F → ℂ}
    (hc : Continuous (fun p : X × B.Levi F => ψ p.1 p.2))
    {φ : B.Levi F → ℂ} (hφ : ∀ m, φ m = ∫ x, ψ x m ∂μ) (m : B.Levi F)
    {M : X → ℝ} (hM : Integrable M μ) (hMb : ∀ (q : LeviUnitary F B) x,
      ‖ψ x (m * unitaryLevi q)‖ ≤ M x) :
    Integrable (fun x => leviCompactTest ν c (ψ x) m 1) μ ∧
      leviCompactTest ν c φ m 1 = ∫ x, leviCompactTest ν c (ψ x) m 1 ∂μ := by
  let : ∀ i : Fin B.length, CompactSpace (K[B.size i, F]) := fun _ => compactSpace_unitaryMatrices
  let : ∀ i : Fin B.length, SecondCountableTopology (K[B.size i, F]) :=
    fun i => secondCountableTopology_unitaryMatrices (F := F) (B.size i)
  have ha : Continuous (fun p : X × LeviUnitary F B => ψ p.1 (m * unitaryLevi p.2)) :=
    hc.comp (continuous_fst.prodMk ((continuous_const.mul continuous_unitaryLevi).comp
      continuous_snd))
  have hex := integral_compactTest_exchange (X := LeviUnitary F B) (μ := μ) (ν := Measure.pi ν)
    ha hM hMb (compactProductWeight c).continuous
  refine ⟨by simpa only [leviCompactTest, mul_one] using hex.1, ?_⟩
  simpa only [leviCompactTest, mul_one, hφ] using hex.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 130000 in
/-- A `K`-finite output whose permuted coarse slice is an integral of transferred input
slices has its slice in the span of permuted coefficient images. The majorant controls
compact families of Levi evaluations of the input slices. -/
theorem TransferData.slice_mem_coefficientImage_of_integral
    (T : TransferData F B s V) (κ : CompactFactor F N) (π : Blocks F B)
    (hU : ∀ i, T.U i = (π i).KFinite) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hi : ∀ i, Set.InjOn (T.L i) (T.U i : Set (GL (B.size i) F → ℂ)))
    (σ : Equiv.Perm (Fin B.length))
    [∀ i, IsProbabilityMeasure (ν i)] [∀ i, (ν i).IsMulLeftInvariant]
    [∀ i, (ν i).IsOpenPosMeasure]
    (g : X → GL N F) (hg : Continuous g)
    {f h : GL N F → ℂ} (hf : f ∈ T.S) (hf' : Continuous (T.transfer κ f))
    (hh : Continuous h) (hhK : h ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (GL N F))
      (unitaryCompact F N))
    (hI : ∀ m : B.Levi F, slice (permutedShape B σ) (permutedParameter σ s) h 1
      (fun i => m (σ⁻¹ i)) = ∫ x, slice B s (T.transfer κ f) (g x) m ∂μ)
    (hmaj : ∀ m : B.Levi F, ∃ M : X → ℝ, Integrable M μ ∧ ∀ (q : LeviUnitary F B) x,
      ‖slice B s (T.transfer κ f) (g x) (m * unitaryLevi q)‖ ≤ M x) :
    slice (permutedShape B σ) (permutedParameter σ s) h 1 ∈
      leviSpan (B := permutedShape B σ) (fun i => (T.U (σ⁻¹ i)).map (T.L (σ⁻¹ i))) := by
  refine slice_mem_of_permutedCompactTests (B := B) (s := s)
    (V := fun i => (T.U i).map (T.L i)) ν σ hh hhK ?_
  intro c hc
  obtain ⟨W, hW, hWI, hWA⟩ := T.exists_finiteDimensional_compactTest_range κ π hU hπ hi ν c hc
  let : FiniteDimensional ℂ W := hW
  let ψ (x : X) := slice B s (T.transfer κ f) (g x)
  let φ (m : B.Levi F) := slice (permutedShape B σ) (permutedParameter σ s) h 1
    (fun i => m (σ⁻¹ i))
  let A (x : X) (m : B.Levi F) := leviCompactTest ν c (ψ x) m 1
  have hcont : Continuous fun p : X × B.Levi F => ψ p.1 p.2 := by
    let e (p : X × B.Levi F) : GL N F × B.Levi F := (g p.1, p.2)
    have he : Continuous e := (hg.comp continuous_fst).prodMk continuous_snd
    let k (p : GL N F × B.Levi F) := slice B s (T.transfer κ f) p.1 p.2
    have hk : Continuous k := continuous_slice_eval (B := B) s hf'
    have heq : k ∘ e = (fun p : X × B.Levi F => ψ p.1 p.2) := rfl
    rw [← heq]
    exact hk.comp he
  have hswap (m : B.Levi F) : Integrable (fun x => A x m) μ ∧
      leviCompactTest ν c φ m 1 = ∫ x, A x m ∂μ := by
    obtain ⟨M, hM, hMb⟩ := hmaj m
    exact compactTest_integral (B := B) ν μ c (ψ := ψ) hcont (φ := φ) hI m hM hMb
  have hm : (fun m => ∫ x, A x m ∂μ) ∈ W :=
    InductionStages.integral_mem μ W (fun x => hWA f hf (g x)) (fun m => (hswap m).1)
  have heq : (fun m => leviCompactTest ν c φ m 1) = fun m => ∫ x, A x m ∂μ :=
    funext fun m => (hswap m).2
  change (fun m => leviCompactTest ν c φ m 1) ∈ leviSpan (B := B) (fun i => (T.U i).map (T.L i))
  rw [heq]
  exact hWI hm

end CompactTest

end Langlands.NormalizedIntertwining.Archimedean.LeviTensor
