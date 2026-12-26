import Langlands.Endoscopy.Tempered.WingBlockActionStatement
import Langlands.Endoscopy.Tempered.WingGenericActionProof
import Langlands.Endoscopy.Tempered.EvenSignedLiftProof
import Langlands.Endoscopy.Tempered.EvenLeviTopologyProof
import Langlands.Endoscopy.Tempered.SignedCycleModelsProof
import Langlands.Endoscopy.Tempered.GLCycleSourceProof
import Langlands.Endoscopy.Tempered.LeviProductTransferProof
import Langlands.Endoscopy.Tempered.CycleFactorTransferProof

/-! # Paired action on a split even wing from the original inducing blocks: proof -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open GeneralLinear EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open Langlands.Endoscopy.Classification

universe u v x s k w₀ v₀ w₁ i₀ g₀ r₀ o₀ a₀ d₀ d₁ a₁ l₁ e₁ k₁ v₁

private theorem wingLine {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : UnitaryAdditiveCharacter F.Carrier) {n : ℕ} (hn : 0 < n)
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F.Carrier) V)
    (hi : π.IsIrreducible) (ht : F.canonicalTopologicalData.IsTempered π) :
    Module.finrank ℂ (functionals (upperUnipotent n F.Carrier)
      (entrywiseCharacter ψ.complex n) π) = 1 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    obtain ⟨a⟩ := (RankinSelberg.analyticTemperedWhittakerType F ψ π hi ht).2.2
    rw [entrywiseCharacter_eq_standardCharacter]
    exact a.finrank_eq.trans (Module.finrank_self ℂ)

private theorem wingChart_eq {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    {m : ℕ} {d : F.Carrierˣ} (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
    (e : c.finish.Blocks F.Carrier ≃ₜ* (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M)
    (he : IsEvenWingChart F (d := d) c r e) (f : c.finish.Blocks F.Carrier →*
      (standardParabolic F (⟨c, some r⟩ : StandardFlag m d)).M)
    (hf : IsWingLeviProduct F (d := d) c r f) : f = e.toMonoidHom := by
  apply MonoidHom.ext
  intro a
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro y z
  obtain ⟨i, rfl⟩ := (Comparison.coordEquiv m).surjective y
  obtain ⟨j, rfl⟩ := (Comparison.coordEquiv m).surjective z
  exact (hf a i j).trans (he a i j).symm

open scoped Classical
set_option maxHeartbeats 12000000 in
theorem wingBlockAction :
    WingBlockActionStatement.{u,v,x,s,k,w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀,d₀,d₁,a₁,l₁,e₁,k₁,v₁} := by
  intro W _ _ K B D₀ p hp F m hm ih d c r ψ flag P U χ U₀ χ₀ σ G _ _ _ _ _
  obtain ⟨e, he⟩ := (evenLeviTopologyStatement F m d).2 c r
  refine ⟨e, he, fun D => ⟨(evenSignedLift F m d).2 c r e he D, ?_⟩⟩
  obtain ⟨C, n, hn, β, θ, b₀, hsign, hpos, hpar, hfirst, hβ, hθ, ht, hmap, hchar, hmodel⟩ :=
    signedCycleModels.{0,u,v,u,x} c.finish.width D.perm D.size D.sign (H := G)
      (fun n => glTwistContinuous σ n (one_mul _) continuous_id)
      (fun n => glTwist_glTwist σ n (one_mul _))
  let src := glCycleSource.{w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀,u,u,v,d₀,v}
  have hsmall (i) : ∃ M : (Classification.Index.splitEven (m + 1) :
      Classification.Index (Quadratic W)).ProperLevi, n i ∈ M.blocks := by
    obtain ⟨M, hM⟩ := src.1 (Quadratic W) m hm c (C.pos ⟨i,0⟩)
    exact ⟨M, by rw [hM, hn i 0]; exact List.mem_singleton_self _⟩
  have hrot : ∀ i a j, θ i a j = if j = Fin.last (C.m i) then
      cycleTwist σ (one_mul 1) (n i) (C.sign i) (a (finRotate (C.m i + 1) j))
      else a (finRotate (C.m i + 1) j) := by
    intro i a j
    rw [ht]
    by_cases hi : C.sign i = 0
    · simp only [flipBy, cycleTwist, hi, ite_true, MulEquiv.refl_apply]
    · simp only [flipBy, cycleTwist, ite_eq_right hi]; rfl
  refine ⟨C, n, hn, β, θ, b₀, ?_, hsign, hpos, hpar, hfirst, hβ, hθ, hrot, ?_⟩
  · intro i
    obtain ⟨M, hM⟩ := hsmall i
    exact ⟨hn i 0 ▸ c.finish.width_pos (C.pos ⟨i,0⟩),
      ((Classification.standardDescent (Quadratic W)).2 _ M).2 (n i) hM⟩
  intro H N ξ N₀ ξ₀ α _ _ _ ν _ μ₀ _ μ hν w hw X _ _ π hπ A V _ _ ρ hρ htemp π₀ Y
  obtain ⟨f, hf, ⟨b'⟩⟩ := hρ
  have hf' := wingChart_eq F (d := d) c r e he f hf
  subst f
  let braw : π.Equiv ((FiniteTensor.external ρ).comp e.symm.toMonoidHom) := by
    refine Representation.Equiv.mk b'.toLinearEquiv ?_
    intro h
    have hb := b'.isIntertwining' (e.symm h)
    change b'.toLinearMap.comp (π (e (e.symm h))) =
      (FiniteTensor.external ρ (e.symm h)).comp b'.toLinearMap at hb
    rw [e.apply_symm_apply] at hb
    exact hb
  have hact : ∀ h, e.symm (w.levi h) = D.act (e.symm h) := by
    intro h
    obtain ⟨a, rfl⟩ := e.surjective h
    rw [hw, e.symm_apply_apply, e.symm_apply_apply]
  obtain ⟨⟨b⟩, hY⟩ := hmodel w.levi.toMulEquiv e.symm.toMulEquiv hact ρ
    (fun j => ⟨(htemp j).2.isAdmissible, (htemp j).1⟩) π braw A
  let ha₀ : ∀ i, IsAdmissible (π₀ i) := fun i => (hY i).1
  have hline : ∀ i, Module.finrank ℂ (functionals (N₀ i) (ξ₀ i) (π₀ i)) = 1 := by
    intro i
    let j := C.pos ⟨i,0⟩
    exact ((hY i).2.2.2.2.2 (fun n => upperUnipotent n F.Carrier)
      (entrywiseCharacter ψ.complex)).trans
        (wingLine F ψ (c.finish.width_pos j) (ρ j) (htemp j).1 (htemp j).2)
  refine ⟨b, ha₀, fun i => ⟨hline i, (hY i).2.2.2.2.1⟩, ?_⟩
  intro Single hsrc Z _ _ _ _ _ _ _ _ _ κ _ Γ O E L _ q R₀ _ _ τ ha hsingle paired hdef
  have hμ : ν.map α = Measure.pi μ := by
    calc
      _ = (ν.map e.symm).map β :=
        (Measure.map_map β.continuous.measurable e.symm.continuous.measurable).symm
      _ = Measure.pi μ := by rw [hν]; exact hmap μ₀
  have haxes := (hchar (fun n => upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex)
    (preservesCharacter_glTwist σ (one_mul _) ψ.complex (fun _ => rfl))).2
  have transfer : CycleFactorTransferStatement.{0,u,d₁,a₁,l₁,e₁,u} := cycleFactorTransfer
  let Match := fun i => CycleMatch (μ₀ (n i)) (C.m i) (Single i)
  have hcy : ∀ i, IsGLCycle.{u,u,u,v,v} σ (one_mul 1) (n i) (C.m i) (C.sign i)
      (μ i) (θ i) (N i) (ξ i) (Y i) (Match i) := by
    intro i
    obtain ⟨M, hi⟩ := hsmall i
    obtain ⟨ω, hω, hspan⟩ := finrank_eq_one_iff'.mp (hline i)
    exact (src.2 B D₀ _ M ih (n i) hi σ (one_mul 1) (C.sign i) (μ₀ (n i)) (π₀ i) (ha₀ i)
      (N₀ i) (ξ₀ i) ω (Single i) hω (fun ℓ => (hspan ℓ).imp fun _ h => h.symm)
      (hsrc i) (C.m i) (θ i) (hrot i) (Y i) ⟨Representation.Equiv.refl _⟩).2
  have intertwine (w' : Lift P P) (hw' : IsEvenWingLift F (d := d) c r e D w') :
      ∀ h i, α (w'.levi h) i = θ i (α h i) := by
    intro h i
    obtain ⟨a, rfl⟩ := e.surjective h
    rw [hw']
    change β (e.symm (e (D.act a))) i = θ i (β (e.symm (e a)) i)
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact hθ a i
  have hlevi := intertwine w hw
  have hc : ∀ i, Continuous (θ i) := by
    intro i
    have ht := (continuous_apply i).comp (α.continuous.comp (w.levi.continuous.comp
      (α.symm.continuous.comp (continuous_mulSingle (A := H) i))))
    apply ht.congr
    intro a
    change α (w.levi (α.symm (Pi.mulSingle i a))) i = θ i a
    rw [hlevi, α.apply_symm_apply, Pi.mulSingle_eq_same]
  let : ∀ i, (μ i).IsHaarMeasure :=
    fun i => Measure.pi.isHaarMeasure (fun _ : Fin (C.m i + 1) => μ₀ (n i))
  have hmatch : ∀ i f z, Match i f z → ∃ g : SchwartzBruhat (Z i),
      (∀ γ, O.factorSum i γ f = E.factorSum i γ g) ∧
      ∑ a, q i a * Character.distribution (κ i) (τ i a) (ha i a) g = z := by
    intro i f z hf
    let t := cycleTwist σ (one_mul 1) (n i) (C.sign i)
    have ht : Continuous t.toMonoidHom := by
      have hd : Continuous (fun a : GeneralLinear (n i) F.Carrier =>
          fun _ : Fin (C.m i + 1) => a) := continuous_pi fun _ => continuous_id
      apply ((continuous_apply (Fin.last (C.m i))).comp ((hc i).comp hd)).congr
      intro a
      change θ i (fun _ => a) (Fin.last (C.m i)) = t a
      rw [hrot, ite_eq_left rfl]
    obtain ⟨g, hg, hval⟩ := transfer O E i (hc i) (μ₀ (n i)) t.toMonoidHom ht (C.m i)
      (ContinuousMulEquiv.refl (H i)) (Single i) _ (hsingle i) f z hf
    exact ⟨g, hg, by simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hval⟩
  have convertPair (w' : Lift P P) (A' : (w'.act π).Equiv π)
      (hw' : IsEvenWingLift F (d := d) c r e D w') (hpair : paired A'.toLinearMap) :
      ∀ (f : ∀ i, SchwartzBruhat (H i)) (z : Fin C.n → ℂ), (∀ i, Match i (f i) (z i)) →
      twistedDistribution ν π hπ A'.toLinearMap
        (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) = ∏ i, z i := by
    intro f z hf
    have ht := (leviProductTransfer μ θ hc κ Γ O E).2 q τ ha Match hmatch P w' ν α hμ
      (intertwine w' hw') (X := fun _ : Unit => X) (fun _ => π) (fun _ => hπ)
      (fun _ => A') (fun _ => 1) (by intro g k hprod; simpa using hpair g k hprod) f z hf
    simpa using ht
  have h := wingGenericAction.{u,v,x,v,s,k} F m hm d c r ψ e D w he hw C n hn ν μ β θ
    hμ hθ haxes π hπ A Y b Match (fun i => ⟨(hY i).2.2.1, (hY i).2.2.2.1⟩) hcy
    (convertPair w A hw hdef)
  exact ⟨h.2.1, fun w' A' hw' hpair => h.2.2.1 w' A' hw' (convertPair w' A' hw' hpair),
    h.2.2.2⟩

end Langlands.Endoscopy.Tempered
