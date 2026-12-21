import Langlands.Endoscopy.Tempered.WingGenericActionStatement
import Langlands.Endoscopy.Tempered.BlockRegroupingProof
import Langlands.Endoscopy.Tempered.EvenWhittakerRestrictionProof
import Langlands.Endoscopy.Tempered.ClassicalGenericActionProof
import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellProof
import Langlands.Representation.Smooth.Transfer.PullbackProof

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open GeneralLinear EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v x y s k

/-- The signed permutation has finite order on the completed blocks, including
any cycle through the last pair. -/
private theorem wingOrder
    {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} (c : Cuts m)
    (D : SignedBlocks c.finish.width) :
    ∃ l : ℕ, 0 < l ∧ ∀ a : c.finish.Blocks F.Carrier, (D.act)^[l] a = a := by
  obtain ⟨_, _, _, l, hl, _, _, _, _, h⟩ :=
    blockRegrouping.{0, u, 0} c.finish.width D.perm D.size D.sign
  let _ : ∀ n, LocallyCompactSpace (GeneralLinear n F.Carrier) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F.Carrier
  let _ : ∀ n, SecondCountableTopology (GeneralLinear n F.Carrier) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier
  let _ : ∀ n, MeasurableSpace (GeneralLinear n F.Carrier) := fun _ => borel _
  let _ : ∀ n, BorelSpace (GeneralLinear n F.Carrier) := fun _ => ⟨rfl⟩
  let σ := (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
  exact ⟨l, hl, (h (H := fun n => GeneralLinear n F.Carrier)
    (fun n => glTwistContinuous σ n (one_mul _) continuous_id)
    (fun n => glTwist_glTwist σ n (one_mul _))).1⟩

set_option maxHeartbeats 6000000 in
/-- In the connected split wing the paired map is a tensor of normalized GL
cycle extensions. It is independent of the lift with the same signed action
and transfer identity, and the induced self-map fixes each generic summand
pointwise under the stated Jacquet and multiplicity hypotheses. -/
theorem wingGenericAction : WingGenericActionStatement.{u, v, x, y, s, k} := by
  intro p hp F m _ d c r ψ flag P U χ U₀ χ₀ e D w he hw C n hn H N ξ
    _ _ _ ν _ _ _ _ _ _ μ _ β θ α hμ hθ haxes X _ _ π hπ A V _ _ ρ b Match
    hρ hcy paired hA
  have hd := (evenWhittakerRestriction F m d ψ.complex).2.2 c r e he
  obtain ⟨l, hl, hpow⟩ := wingOrder F c D
  have hlevi : ∀ h i, α (w.levi h) i = θ i (α h i) := by
    intro h i
    obtain ⟨a, rfl⟩ := e.surjective h
    rw [hw]
    change β (e.symm (e (D.act a))) i = θ i (β (e.symm (e a)) i)
    rw [e.symm_apply_apply, e.symm_apply_apply, hθ]
  have hord : ∃ z : ℕ, 0 < z ∧ ∀ h, (⇑w.levi)^[z] h = h := by
    have hs : Function.Semiconj e D.act w.levi := fun a => (hw a).symm
    refine ⟨l, hl, fun h => ?_⟩
    obtain ⟨a, rfl⟩ := e.surjective h
    rw [← hs.iterate_right l a, hpow]
  -- Transport the cycle axes to the restricted Whittaker datum.
  choose axis haxis using haxes
  let ι : ∀ i, N i →* U₀ := fun i =>
    { toFun := fun h => ⟨e (fun j => (axis i h j).val),
        (hd.1 _).2 (fun j => (axis i h j).property)⟩
      map_one' := by
        apply Subtype.ext
        change e (fun j => (axis i 1 j).val) = 1
        rw [map_one]
        exact map_one e
      map_mul' := by
        intro a b
        apply Subtype.ext
        change e (fun j => (axis i (a*b) j).val) =
          e (fun j => (axis i a j).val) * e (fun j => (axis i b j).val)
        rw [map_mul]
        exact map_mul e (fun j => (axis i a j).val) (fun j => (axis i b j).val) }
  have hi : ∀ i h, α (ι i h) = Pi.mulSingle i (h : H i) := by
    intro i h
    change β (e.symm (e fun j => (axis i h j).val)) = _
    rw [e.symm_apply_apply]
    exact (haxis i h).1
  have hχ : ∀ i h, χ₀ (ι i h) = ξ i h := by
    intro i h
    exact (hd.2 (axis i h) (ι i h).property).trans (haxis i h).2
  have hmatch := fun i => cycleNormalization (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
    (one_mul 1) (n i) (C.m i) (C.sign i) (μ i) (θ i) (N i) (ξ i) (ρ i)
    (hρ i).1 (Match i) (hcy i)
  choose T hT using fun i => (hmatch i).2
  -- The endpoint selects a cycle for the singleton sum in `leviNormalization`.
  -- It need not be fixed by the signed permutation.
  let j := (C.pos.symm ⟨m+1, Finset.mem_insert_self _ _⟩).1
  have hcalc : ∀ (w' : Lift P P) (A' : (w'.act π).Equiv π),
      w'.levi = w.levi → paired A'.toLinearMap →
      (∀ y, b (A' y) = PiTensorProduct.map (fun i => (T i).toLinearMap) (b y)) ∧
      ∀ ω : functionals U₀ χ₀ π, ω.val.comp A'.toLinearMap = ω.val := by
    intro w' A' hw' ha
    have t := leviNormalization (H := H) P w' ν j μ α θ hμ
      (by rw [hw']; exact hlevi) (by rw [hw']; exact hord)
      (J := Unit) (X := fun _ => X) (V := fun _ => V) (fun _ => π) (fun _ => hπ)
      (fun _ => A') (fun _ => ρ) (fun _ i => (hρ i).1) (fun _ => b)
      (fun _ i => (hρ i).2) (fun a d had => (had (Subsingleton.elim a d)).elim)
      (fun _ => 1) (fun _ => 1) (fun _ => T) Match (fun i => (hmatch i).1)
      (fun f z hf => by simpa using ha f z hf)
      (fun f z hf => by simpa using (hT j).1 f z hf)
      (fun i _ _ => (hT i).1) () one_ne_zero
    exact ⟨fun y => by simpa using t.1 y,
      (t.2 U₀ χ₀ N ξ ι hi hχ).2 (fun i ℓ => by simpa using (hT i).2 ℓ)⟩
  obtain ⟨htens, hω⟩ := hcalc w A rfl hA
  refine ⟨?_, ⟨T, fun i => (hT i).2, htens⟩, ?_, hω, ?_⟩
  · intro i
    rw [← hn i 0]
    exact lt_of_le_of_lt ((Nat.sub_le _ _).trans (c.finish.bounds _ (C.pos ⟨i,0⟩).property).2)
      (by omega)
  · intro w' A' hw' ha
    have hh : w'.levi = w.levi := by
      apply ContinuousMulEquiv.ext
      intro h
      obtain ⟨a, rfl⟩ := e.surjective h
      exact (hw' a).trans (hw a).symm
    refine ⟨hh, LinearMap.ext fun y => b.injective ?_⟩
    exact ((hcalc w' A' hh ha).1 y).trans (htens y).symm
  · intro R Δ hgen
    apply selfMapFixesGeneric (J := Unit) (V := fun _ => X) P w
      (fun _ : Unit => π) (fun _ => R) (fun _ => A)
      (fun _ => Δ) U χ (fun _ h => (hgen h).1)
    intro _ h
    obtain ⟨_, hd', ω, Ω, Ω', hnω, hnΩ, hΩ, hΩ', hR⟩ := hgen h
    obtain ⟨hP, hdom⟩ := closedStatement F m d flag
    refine ⟨Ω, Ω', hnΩ, hR, ?_⟩
    exact jacquetValue_comp_map (jacquetCell F flag) χ P A hΩ hΩ' hd' hP hdom
      (openCellStatement F m d flag)
      (whittakerKernelStatement F m d flag ψ)
      (isSmooth_comp _ (projectionStatement F m d flag)
        (isSmooth_comp _ w.levi.symm.continuous hπ.1))
      (hω ω) (fun h => hnω (Subtype.ext h))

end Langlands.Endoscopy.Tempered
