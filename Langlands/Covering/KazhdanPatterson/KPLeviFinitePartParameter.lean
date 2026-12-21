import Langlands.Covering.KazhdanPatterson.KPLeviInfiniteCoefficients
import Langlands.Covering.KazhdanPatterson.KPLeviSingletonBlocks

/-! # The Levi parameter criterion with only finite-place coefficient hypotheses -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 50000
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Global GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open scoped _root_.InnerProductSpace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {M H G E : Type} [Group M] [Group H] [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Pullback by a surjective homomorphism detects finite cyclic coefficients. -/
theorem HasFiniteCyclicCoefficients.of_surjective {ρ : Representation ℂ G E}
    (f : H →* G) (hs : Function.Surjective f) {x : E}
    (h : HasFiniteCyclicCoefficients (ρ.comp f) x) : HasFiniteCyclicCoefficients ρ x := by
  choose s he using hs
  obtain ⟨W,hW,hw⟩ := h
  let l : W →ₗ[ℂ] G → ℂ := {
    toFun := fun w g => w.val (s g)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨l.range,inferInstance,fun A hA => ?_⟩
  refine ⟨⟨_,hw A (fun g => hA (f g))⟩,?_⟩
  funext g
  change ⟪ρ (f (s g)) x,A x⟫_ℂ = _
  rw [he]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)

namespace KPTraceCoverData

theorem finitePart_equiv [CompleteSpace E] [Nontrivial E] (hr : 0 < r)
    (h1 : KPMezoAssumptionOne n (r+1) c) {ρ : Representation ℂ M E}
    (hn : ∀ m y, ‖ρ m y‖ = ‖y‖) (hi : IsIrreducibleAction ρ)
    (j : G →* M) (hj : IsCentralizerFactor j) (e : C.idelePower ≃* G)
    (hc : letI := C.topology
          letI := C.datum.adelicTopology
          ∀ x, Continuous fun g => ρ (j (e g)) x)
    (hf : C.HasFinitePartCoefficients ρ (j.comp e.toMonoidHom)) :
    ∃ y, y ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp j) y := by
  have he : IsCentralizerFactor e.toMonoidHom := by
    intro g
    exact ⟨1,fun _ => Commute.one_left _,e.symm g,by simp⟩
  obtain ⟨y,hy,h⟩ := C.exists_finite_of_finitePart hr h1 hn hi _ (hj.comp he) hc hf
  exact ⟨y,hy,.of_surjective e.toMonoidHom e.surjective h⟩

variable (B : BlockShape (r+1)) (X : ∀ i, KPTraceCoverData hζ (B.size i) c)
local notation "P" => kpNumberFieldAdelicProjection C.datum

theorem continuous_powerInclusion_equiv (i : Fin B.length) :
    letI := C.topology
    letI := (X i).topology
    letI := C.datum.adelicTopology
    letI := (X i).datum.adelicTopology
    Continuous fun a => C.powerBlockInclusion B i (C.idelePowerBlockEquiv B X (Nat.succ_pos r) i a) := by
  let := C.topology
  let := (X i).topology
  let := C.datum.adelicTopology
  let := (X i).datum.adelicTopology
  have h := ((C.continuous_fullBlockEquiv B X (Nat.succ_pos r) i).comp
    (continuous_subtype_val (p := fun x => x ∈ (X i).idelePower))).subtype_val
  apply h.congr
  intro a
  exact congrArg Subtype.val (C.fullBlockEquiv_idelePower B X (Nat.succ_pos r) i a)

namespace LeviSummand
variable {C} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
variable {Q : C.LeviQuotientData (kpLeviShape l hs)} (S : C.LeviSummand (kpLeviShape l hs) Q)
  (Y : ∀ i : Fin k, KPTraceCoverData hζ (l i + 1) c)

/-- Test only the finite part of each block of size at least two. -/
def HasFinitePlaceCoefficients : Prop :=
  ∀ i, 0 < l i → (Y i).HasFinitePartCoefficients S.action
    ((C.powerBlockInclusion (kpLeviShape l hs) i).comp (C.idelePowerBlockEquiv (kpLeviShape l hs) Y (Nat.succ_pos r) i).toMonoidHom)

theorem higher_of_finitePlaces (h1 : KPMezoAssumptionOne n (r+1) c)
    (hf : S.HasFinitePlaceCoefficients Y) : S.HasHigherBlockCoefficients := by
  have := S.completeSpace
  have := S.nontrivial
  intro i hi
  have hi' : 0 < l i := Nat.lt_of_succ_lt_succ hi
  have hle : l i + 1 ≤ r+1 := (Finset.single_le_sum (f := fun j => l j + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hs
  have hsmall : KPMezoAssumptionOne n (l i + 1) c := fun a ha hb => h1 a ha (hb.trans hle)
  refine (Y i).finitePart_equiv (ρ := S.action) hi' hsmall S.norm_action S.irreducible_action _
    (C.powerBlockFactor (kpLeviShape l hs) h1 i) (C.idelePowerBlockEquiv (kpLeviShape l hs) Y (Nat.succ_pos r) i) ?_ (hf i hi')
  let := C.topology
  let := (Y i).topology
  let := C.datum.adelicTopology
  let := (Y i).datum.adelicTopology
  intro x
  exact (S.continuous_action x).comp (C.continuous_powerInclusion_equiv (kpLeviShape l hs) Y i)

end LeviSummand
end KPTraceCoverData

/-- A finite-place criterion for the parameter of the induced spherical line. -/
theorem KPLeviParameter.of_finitePlaces [CompactSpace (AdeleQuotient K)]
    {C : KPTraceCoverData hζ (r+1) c} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
    {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (S : C.LeviSummand (kpLeviShape l hs) Q) (hl : S.Induces V u)
    (Y : ∀ i : Fin k, KPTraceCoverData hζ (l i + 1) c) (hf : S.HasFinitePlaceCoefficients Y) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u :=
  .of_separateCoefficients h1 hk e he Q S hl (S.separate_of_higher h1 (S.higher_of_finitePlaces Y h1 hf))

end Langlands.KazhdanPatterson
