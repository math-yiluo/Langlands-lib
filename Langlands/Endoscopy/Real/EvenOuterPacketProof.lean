import Langlands.Endoscopy.Real.EvenOuterPacketStatement
import Langlands.Endoscopy.Real.EvenLabelsProof
import Langlands.Endoscopy.Real.RefinedIrreducibleLabelProof
import Langlands.Endoscopy.Real.RefinedComponentDescentProof
import Langlands.Endoscopy.Real.CorrectedPacketLiftProof
import Langlands.Endoscopy.Real.OuterPacketSumProof

/-! # The corrected outer sum for an even orthogonal paired packet -/

open MeasureTheory SemidirectProduct Langlands.RealReductive

namespace Langlands.Endoscopy.Real

open Packet Multiplicative

universe u v w s t d i j

/-- For a fixed extension, recognize the corrected representative by the
character of its original label and the twisted intertwining relation. -/
private theorem correctedExtension_iff {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
    {D : Type d} [Group D] {C : Type t} [Group C]
    (p : D →* C) (q : C →* A) (ε : A →* ℂˣ) (η : q.ker →* ℂˣ)
    (π : HilbertRepresentation.{u,w} G) (B : RefinedFibre.{u,v,s,d,j} φ D)
    (idx : ComponentExtension (q.comp p) (η.comp (componentKernelMap p q)) ≃ B.Index)
    (hval : ∀ σ x, (B.label (idx σ)).dual.character x⁻¹ = (σ.val x : ℂ))
    (hc : HasCorrectedLift p q ε η (fun σ => B.rep (idx σ)) π)
    (ρ : ComponentExtension q η) (T : (G ⋊[φ] A) →* (π.Space →L[ℂ] π.Space))
    (hT : T.comp inl = π.action) :
    IsPacketExtension π (correctedLift p q ε η (fun σ => B.rep (idx σ))) ρ T ↔
      ∃ (l : B.Index) (e : π.Space ≃L[ℂ] (B.rep l).Space),
        (∀ x, (B.label l).dual.character x⁻¹ = (ρ.val (p x) : ℂ)) ∧
        ∀ g x, e (T g x) = (ε g.right : ℂ) • (B.rep l).action g (e x) := by
  obtain ⟨U, hU⟩ := hc.2 ρ
  constructor
  · rintro ⟨-, e, he⟩
    refine ⟨idx (ρ.inflate p), e.trans U.symm, hval _, fun g x => ?_⟩
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [U.symm_apply_eq, he, map_smul, ← hU, U.apply_symm_apply]
  · rintro ⟨l, e, hl, he⟩
    obtain ⟨σ, rfl⟩ := idx.surjective l
    have hσ : σ = ρ.inflate p :=
      Subtype.ext (MonoidHom.ext fun x => Units.ext ((hval σ x).symm.trans (hl x)))
    subst σ
    refine ⟨hT, e.trans U, fun g x => ?_⟩
    simp only [ContinuousLinearEquiv.trans_apply]
    rw [he, map_smul, ← hU]

/-- A refined label and its scalar index give the same weighted trace. -/
private theorem refinedTerm_iff {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [Group A] [TopologicalSpace A] {φ : A →* MulAut G}
    {D : Type d} [Group D] {q : D →* A} {ξ : q.ker →* ℂˣ}
    (B : RefinedFibre.{u,v,s,d,j} φ D) (idx : ComponentExtension q ξ ≃ B.Index)
    (hval : ∀ σ x, (B.label (idx σ)).dual.character x⁻¹ = (σ.val x : ℂ))
    (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ)
    (r : D) (a : A) (b : ℂ) :
    (∃ l, HasTwistedTraceOn ((B.rep l).action.comp inl) H μ f
      ((B.label l).dual.character r⁻¹ • (((1 : A →* ℂˣ) a : ℂ) • (B.rep l).action (inr a))) b) ↔
    ∃ σ : ComponentExtension q ξ, HasTwistedTraceOn ((B.rep (idx σ)).action.comp inl) H μ f
      ((((σ.val r⁻¹)⁻¹ : ℂˣ) : ℂ) • (B.rep (idx σ)).action (inr a)) b := by
  rw [← idx.exists_congr_right]
  refine exists_congr fun σ => ?_
  rw [hval, map_inv σ.val, inv_inv, MonoidHom.one_apply, Units.val_one, one_smul]

local notation "Δ" => Multiplicative (ZMod 2)

section
variable {G : Type u} [Group G] [TopologicalSpace G] [TopologicalSpace Δ]
  {φ : Δ →* MulAut G} {D : Type d} [Group D] {ι : Type t} [Fintype ι]
  (F : GoodFamily ι) (hz : F.det (z ι) = 0) (p : D →* Multiplicative (F.OEven hz))
  (ε : Δ →* ℂˣ) (P : PairedPacket.{_,t,i} (HilbertRepresentation.{u,w} G) (F.SOEven hz))
  (B : P.Occ → RefinedFibre.{u,0,s,d,j} φ D)
  (η : P.Occ → (evenProjection F hz).ker →* ℂˣ)
  (idx : ∀ k, ComponentExtension ((evenProjection F hz).comp p)
    ((η k).comp (componentKernelMap p (evenProjection F hz))) ≃ (B k).Index)
  (hval : ∀ k σ x, ((B k).label (idx k σ)).dual.character x⁻¹ = (σ.val x : ℂ))
  (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] (μ : Measure H) (f : G → ℂ) (r : D)

include hval in
/-- The trivial correction identifies the two stable sums by reindexing each fibre. -/
private theorem refinedSum_one_iff (z : ℂ) :
    HasRefinedCosetSum F hz p 1 P B H μ f r z ↔
      HasStableCosetSum (fun k => (η k).comp (componentKernelMap p (evenProjection F hz)))
        P.label (fun k σ => (B k).rep (idx k σ)) H μ f r z := by
  unfold HasRefinedCosetSum HasStableCosetSum
  simp only [MonoidHom.comp_apply]
  refine exists_congr fun S => exists_congr fun b => and_congr_right fun _ =>
    and_congr_left fun _ => forall_congr' fun k => forall_congr' fun _ => ?_
  exact refinedTerm_iff (B k) (idx k) (hval k) H μ f r _ (b k)

include hval in
/-- Reindex the family of ordinary extension characters by the even labels.
The family of operators and the values of their traces stay fixed. -/
private theorem extensionSum_iff
    (E : ∀ k, EvenLabel F hz (P.pairing k) ≃ ComponentExtension (evenProjection F hz) (η k))
    (hE : ∀ k τ x, ((E k τ).val x : ℂ) = τ.val x.toAdd)
    (hc : ∀ k, HasCorrectedLift p (evenProjection F hz) ε (η k)
      (fun σ => (B k).rep (idx k σ)) (P.label k)) (z : ℂ) :
    HasOuterExtensionSum η P.label (fun k => correctedLift p (evenProjection F hz) ε (η k)
      (fun σ => (B k).rep (idx k σ))) H μ f (p r) z ↔
      HasEvenExtensionSum F hz p ε P B H μ f r z := by
  refine and_congr_right fun _ => forall_congr' fun T => forall_congr' fun hT => ?_
  rw [← (Equiv.piCongrRight E).exists_congr_right]
  refine exists_congr fun τ => exists_congr fun c => ?_
  have hτ : ∀ k x, (((Equiv.piCongrRight E τ) k).val x : ℂ) = (τ k).val x.toAdd :=
    fun k => hE k (τ k)
  refine and_congr ?_ ?_
  · refine forall_congr' fun k => and_congr_left fun _ => ?_
    rw [correctedExtension_iff p _ ε (η k) (P.label k)
      (B k) (idx k) (hval k) (hc k) _ (T k) (hT k)]
    simp only [hτ]
  · simp only [hτ]

end

/-- The corrected refined sum exists uniquely and is the weighted sum for
any family of extensions of the connected packet occurrences. -/
theorem evenOuterPacket : EvenOuterPacketStatement.{u,w,s,t,d,i,j} := by
  intro ι _ F hz hodd
  obtain ⟨hq, κ, hκ, hlabels⟩ := evenLabels F hz
  refine ⟨κ, hκ, ?_⟩
  intro G _ _ _ _ _ φ hφ D _ _ p hp ε P B hB H _ _ μ f r hr hf
  let q := evenProjection F hz
  let η (k : P.Occ) := (P.pairing k).toMonoidHom.toHomUnits.comp κ.symm.toMonoidHom
  choose E hE using fun k => hlabels (P.pairing k)
  choose idx hi using fun k => (B k).index p q (η k) (P.label k)
    refinedIrreducibleLabel refinedComponentDescent hp (hB k).2.2
  let R (k : P.Occ) (σ : ComponentExtension (q.comp p) ((η k).comp (componentKernelMap p q))) :=
    (B k).rep (idx k σ)
  obtain ⟨hc, hsum⟩ := correctedPacketLift p hp q ε η P.label R (fun k => (hi k).2)
  let L (k : P.Occ) := correctedLift p q ε (η k) (R k)
  have hstable (z : ℂ) : HasRefinedCosetSum F hz p ε P B H μ f r z ↔
      HasStableCosetSum η P.label L H μ f (p r) z := by
    let c := ε (q (p r))⁻¹
    have h := (refinedSum_one_iff F hz p P B η idx (fun k => (hi k).1) H μ f r
      ((c⁻¹ : ℂˣ) * z : ℂ)).trans (hsum H μ f r _)
    rw [Units.mul_inv_cancel_left c z] at h
    refine Iff.trans ?_ h
    constructor
    · intro hs
      have ht := HasRefinedCosetSum.twist F hz p ε P B H μ f r ε⁻¹ hs
      rw [show ε⁻¹ * ε = 1 from MonoidHom.ext fun x => inv_mul_cancel (ε x)] at ht
      exact ht
    · intro hs
      have ht := HasRefinedCosetSum.twist F hz p 1 P B H μ f r ε hs
      rw [show ε * 1 = ε from MonoidHom.ext fun x => mul_one (ε x),
        Units.mul_inv_cancel_left c z] at ht
      exact ht
  have : Finite (Multiplicative (F.OEven hz)) := Finite.of_surjective p hp
  obtain ⟨hu, heq⟩ := outerPacketSum (ofAdd (1 : ZMod 2)) (by decide) (by decide) φ hφ q
    (hq.mpr hodd) η P.label L (fun k => ⟨(hB k).1, (hB k).2.1, (hc k).1⟩) H μ f (p r) hr hf
  refine ⟨(existsUnique_congr hstable).mpr hu, fun z => (hstable z).trans ((heq z).trans ?_)⟩
  exact extensionSum_iff F hz p ε P B η idx (fun k => (hi k).1) H μ f r E
    (fun k τ x => (hE k).1 τ x.toAdd) hc z

end Langlands.Endoscopy.Real
