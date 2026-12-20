import Langlands.Endoscopy.Tempered.GLCycleSourceStatement
import Langlands.Endoscopy.Tempered.PrincipalBlockProof
import Langlands.Endoscopy.Tempered.CompositeBlockProof
import Langlands.Endoscopy.Tempered.PrincipalCycleMatchProof
import Langlands.Endoscopy.Tempered.CompositeCycleMatchProof
import Langlands.Endoscopy.Tempered.GLCycleWhittakerProof
import Langlands.Endoscopy.Classical.SplitBCLeviProof

/-!
# Proof of the single-block sources of signed GL cycles

This file proves `Langlands.Endoscopy.Tempered.GLCycleSourceStatement`.

* `splitEven_singleBlock` realizes each width of a completed flag as the only
  block of a numerical proper Levi of the split even index.
* `isGLCycle_of_extension` builds `IsGLCycle` along the identity chart from an
  extension carrying the four single-block properties.
* `extension_of_blockCharacterSource` produces that extension from each of the
  three alternatives of `IsBlockCharacterSource`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe u v w i g r o a e l b d x

/-- Each width `n` of the completed flag `c.finish` is the unique block of a numerical
proper Levi of `splitEven (m + 1)`, with residual `splitEven (m + 1 - n)`. -/
theorem splitEven_singleBlock (Q : Type u) (m : ℕ) (hm : 0 < m)
    (c : EvenOrthogonal.Cuts m) (j : c.finish.ends) :
    ∃ M : (Index.splitEven (m + 1) : Index Q).ProperLevi, M.blocks = [c.finish.width j] := by
  have hlt := SplitBC.LeviBlocks.start_lt c.finish j
  have hj := (c.finish.bounds j j.2).2
  have hw : c.finish.width j = (j : ℕ) - c.finish.start j := rfl
  refine ⟨{ residual := Index.splitEven (m + 1 - c.finish.width j)
            same := rfl
            blocks := [c.finish.width j]
            nonempty := List.cons_ne_nil _ _
            positive := ?_
            balance := ?_
            boundary := ?_ }, rfl⟩
  · intro k hk
    rw [List.mem_singleton] at hk
    omega
  · simp only [Index.splitEven, Index.degree, List.sum_cons, List.sum_nil]
    omega
  · intro h
    simp only [Index.splitEven, Index.evenO.injEq] at h
    simp only [List.head?_cons, ne_eq, Option.some.injEq]
    omega

/-- Along the identity chart, an extension with the four single-block properties
realizes the signed cycle of length `m + 1`. -/
theorem isGLCycle_of_extension {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] {n : ℕ}
    [hlc : LocallyCompactSpace (GeneralLinear n E)] [htd : TotallyDisconnectedSpace (GeneralLinear n E)]
    [hsc : SecondCountableTopology (GeneralLinear n E)] [hms : MeasurableSpace (GeneralLinear n E)]
    [hbs : BorelSpace (GeneralLinear n E)] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (t : ZMod 2)
    (μ : Measure (GeneralLinear n E)) [hμ : μ.IsHaarMeasure]
    {V : Type b} [hV : AddCommGroup V] [hVm : Module ℂ V]
    (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
    (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ) (ω : functionals U χ π)
    (Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop)
    (hω : ω ≠ 0) (hspan : ∀ ℓ : functionals U χ π, ∃ c : ℂ, ℓ = c • ω)
    (T : Extension (cycleTwist σ hσ n t) π) (hT0 : t = 0 → ∀ y, T y = y)
    (hTω : ω.val.comp T.toLinearMap = ω.val) (htot : ∀ f, ∃ z, Single f z)
    (hval : ∀ f z, Single f z → twistedDistribution μ π ha T.toLinearMap f = z)
    (m : ℕ) (η : (Fin (m + 1) → GeneralLinear n E) ≃* (Fin (m + 1) → GeneralLinear n E))
    (hη : ∀ h j, η h j = if j = Fin.last m then cycleTwist σ hσ n t (h (finRotate (m + 1) j))
        else h (finRotate (m + 1) j))
    {X : Type x} [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ (Fin (m + 1) → GeneralLinear n E) X)
    (hτ : Nonempty (τ.Equiv (FiniteTensor.external (fun _ : Fin (m + 1) => π)))) :
    IsGLCycle.{l,e,e,b,x} σ hσ n m t (Measure.pi (fun _ : Fin (m + 1) => μ))
      η (cycleSubgroup U m) (cycleCharacter U m χ) τ (CycleMatch μ m Single) := by
  let axis : Fin (m + 1) → U →* cycleSubgroup U m := fun i =>
    ((MonoidHom.mulSingle (fun _ : Fin (m + 1) => GeneralLinear n E) i).comp U.subtype).codRestrict
      (cycleSubgroup U m) (fun u => (mulSingle_mem_cycleSubgroup i u.val).mpr u.prop)
  refine ⟨hlc, htd, hsc, hms, hbs, μ, hμ, ContinuousMulEquiv.refl _, V, hV, hVm, π, ha, T,
    U, χ, ω, axis, Single, ?_, ?_, ?_, ?_, ?_, hω, hspan, hT0, hTω, htot, hval, ?_⟩
  · rw [ContinuousMulEquiv.coe_refl, Measure.map_id]
  · exact hη
  · exact hτ
  · intro i u
    rfl
  · intro i u
    exact cycleCharacter_mulSingle U m χ i u _
  · intro f z
    rfl

/-- Each alternative of `IsBlockCharacterSource` supplies an extension of `π` for the
cycle twist that is the identity for zero sign, fixes every Whittaker functional, and
whose twisted character takes the values of the total relation `Single`. -/
theorem extension_of_blockCharacterSource {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)
    (D : B.Transfers.{u,v,w,i,g,r,o,a}) (G : Index (Quadratic W)) (M : G.ProperLevi)
    (hlow : ∀ y : Key K, y.G.Smaller G → y.G.Tempered y.ψ → D.ECR1 y)
    {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E] (n : ℕ) (hn : n ∈ M.blocks)
    [LocallyCompactSpace (GeneralLinear n E)] [TotallyDisconnectedSpace (GeneralLinear n E)]
    [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (t : ZMod 2)
    (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure]
    {V : Type b} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
    (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ)
    (Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop)
    (hsrc : IsBlockCharacterSource.{u,v,w,i,g,r,o,a,e,l,b,d} D n σ hσ t μ π ha U χ Single) :
    ∃ T : Extension (cycleTwist σ hσ n t) π, (t = 0 → ∀ y, T y = y) ∧
      (∀ ℓ : functionals U χ π, ℓ.val.comp T.toLinearMap = ℓ.val) ∧
      (∀ f, ∃ z, Single f z) ∧
      (∀ f z, Single f z → twistedDistribution μ π ha T.toLinearMap f = z) := by
  rcases hsrc with ⟨ht, rfl⟩ | ⟨ht, Y, _, _, I, q, Ω, T, hq, hΩ, hsrc⟩
  · have hc : cycleTwist σ hσ n t = MulEquiv.refl _ := by simp [cycleTwist, ht]
    rw [hc]
    refine ⟨Representation.Equiv.refl π, fun _ _ => rfl, fun ℓ => LinearMap.comp_id _,
      fun f => ⟨_, rfl⟩, ?_⟩
    rintro f z rfl
    rw [Representation.Equiv.toLinearMap_refl, ← Module.End.one_eq_id, twistedDistribution_one]
  · have hc : cycleTwist σ hσ n t = glTwist σ n hσ := by simp [cycleTwist, ht]
    rw [hc]
    rcases hsrc with ⟨y, α, eπ, hdeg, htemp, hμ, hα, hext, hT, rfl⟩ |
      ⟨yp, ym, Q, α, eπ, -, -, -, hμ, hα, hext, hId, hT, rfl⟩
    · obtain ⟨A, -, hAℓ, hAmatch⟩ := principalBlock.{u,v,w,i,g,r,o,a,e,l,b,d}
        B D G M hlow y n hn hdeg htemp σ hσ μ α hμ hα π ha eπ I q hq U χ Ω T hΩ hext
      exact ⟨A, fun h0 => absurd h0 ht, hAℓ, principalMatch_total D y α hT, hAmatch⟩
    · obtain ⟨A, -, hAℓ, hAmatch⟩ := compositeBlock.{u,v,w,i,g,r,o,a,e,l,b,d}
        Q hId n σ hσ μ α hμ hα π ha eπ I q hq U χ Ω T hΩ hext
      exact ⟨A, fun h0 => absurd h0 ht, hAℓ, compositeMatch_total Q α hT, hAmatch⟩

theorem glCycleSource : GLCycleSourceStatement.{u,v,w,i,g,r,o,a,e,l,b,d,x} := by
  refine ⟨splitEven_singleBlock, ?_⟩
  intro W _ _ K B D G M hlow F _ E _ _ _ _ _ n hn _ _ _ _ _ σ hσ t μ _ V _ _ π ha U χ ω Single
    hω hspan hsrc m η hη X _ _ τ hτ
  refine ⟨((Classification.standardDescent (Quadratic W)).2 G M).2 n hn, ?_⟩
  obtain ⟨T, hT0, hTℓ, htot, hval⟩ :=
    extension_of_blockCharacterSource B D G M hlow n hn σ hσ t μ π ha U χ Single hsrc
  exact isGLCycle_of_extension σ hσ t μ π ha U χ ω Single hω hspan T hT0 (hTℓ ω) htot hval
    m η hη τ hτ

end Langlands.Endoscopy.Tempered
