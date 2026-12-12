import Langlands.Representation.Archimedean.TwistedGKLayerProof
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.HarishChandraTwistIntertwiningProof
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotientProof
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry
import Langlands.Representation.RealReductive.SwappedLefschetzTraceProof
import Langlands.Representation.RealReductive.TwistedTraceAdditivityProof
import Langlands.Representation.RealReductive.TwistedTraceFiniteLengthStatement

/-! # Proof of twisted trace comparison in finite length -/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private abbrev hcModule (V : HilbertRepresentation.{v, w} G) : GKModule.{u, v, w} R :=
  GKModule.ofRepresentation V.toFrechet (harishChandraKAction R _) (harishChandraLieAction R _)
    (isHarishChandraModuleOf_harishChandra R _)

private abbrev Stable (X : GKModule.{u, v, w} R) :=
  GKStableSubspaces X.compactAction X.lieAction

private def stableComap {X Y : GKModule.{u, v, w} R} (p : X.Space →ₗ[ℂ] Y.Space)
    (hp : X.IsIntertwiner Y p) (W : Stable R Y) : Stable R X :=
  ⟨W.val.comap p, fun k x hx => by
    change p (X.compactAction k x) ∈ W.val
    rw [hp.1 k x]
    exact W.prop.1 k _ hx, fun Z x hx => by
    change p (X.lieAction Z x) ∈ W.val
    rw [hp.2 Z x]
    exact W.prop.2 Z _ hx⟩

private def stableMap {X Y : GKModule.{u, v, w} R} (p : X.Space →ₗ[ℂ] Y.Space)
    (hp : X.IsIntertwiner Y p) (W : Stable R X) : Stable R Y :=
  ⟨W.val.map p, by
    constructor
    · rintro k _ ⟨x, hx, rfl⟩
      exact ⟨_, W.prop.1 k x hx, hp.1 k x⟩
    · rintro Z _ ⟨x, hx, rfl⟩
      exact ⟨_, W.prop.2 Z x hx, hp.2 Z x⟩⟩

private theorem hasFiniteLength_of_strictMono {X Y : GKModule.{u, v, w} R}
    (f : Stable R X → Stable R Y) (hf : StrictMono f) (hY : Y.HasFiniteLength) :
    X.HasFiniteLength :=
  ⟨(InvImage.wf f hY.1).mono (fun _ _ h => hf h),
    (InvImage.wf f hY.2).mono (fun _ _ h => hf h)⟩

private theorem twistPreservesHarishChandraSpace
    (V : HilbertRepresentation.{v, w} G) (hadm : IsAdmissibleLC V.action R.maximalCompact)
    (θ : G →* G) (θK : R.maximalCompact →* R.maximalCompact)
    (hθK : ∀ k : R.maximalCompact, (θK k : G) = θ k)
    (I : V.Space →L[ℂ] V.Space)
    (hI : ∀ g x, I (V.action (θ g) x) = V.action g (I x)) :
    ∃ IK : Module.End ℂ (harishChandraSpace R V.toFrechet), ∀ x, (IK x).val = I x.val := by
  have hPres (x : harishChandraSpace R V.toFrechet) : I x.val ∈ harishChandraSpace R V.toFrechet := by
    let y : V.toFrechet.Space := x.val
    let z : V.toFrechet.Space := I y
    have hx : y ∈ harishChandraSpace R V.toFrechet := x.property
    change z ∈ harishChandraSpace R V.toFrechet
    rw [harishChandraSpace_eq_kFiniteVectors R V.toFrechet hadm, mem_kFiniteVectors_iff] at hx ⊢
    change FiniteDimensional ℂ
      (Submodule.span ℂ (Set.range fun k : R.maximalCompact => V.action k (I y)))
    let C : Submodule ℂ V.Space :=
      Submodule.span ℂ (Set.range fun k : R.maximalCompact => V.action k y)
    have : FiniteDimensional ℂ C := hx
    apply Submodule.finiteDimensional_of_le (S₂ := C.map I.toLinearMap)
    apply Submodule.span_le.2
    rintro _ ⟨k, rfl⟩
    refine ⟨V.action (θK k) y, Submodule.subset_span ⟨θK k, rfl⟩, ?_⟩
    change I (V.action (θK k) y) = V.action k (I y)
    rw [hθK]
    exact hI k y
  exact ⟨(I.toLinearMap.comp (harishChandraSpace R V.toFrechet).subtype).codRestrict _ hPres,
    fun _ => rfl⟩

private theorem isGKSubmodule_map_twist (V : HilbertRepresentation.{v, w} G)
    (θ : G →* G) (θK : R.maximalCompact →* R.maximalCompact)
    (D₀ : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra) (D : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra)
    (hθK : ∀ k : R.maximalCompact, (θK k : G) = θ k)
    (hExp : ∀ X : R.lieAlgebra, θ (R.exp X) = R.exp (D₀ X))
    (hD : ∀ X : R.lieAlgebra, D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D₀ X)
    (I : V.Space →L[ℂ] V.Space)
    (hI : ∀ g x, I (V.action (θ g) x) = V.action g (I x))
    (IK : Module.End ℂ (hcModule R V).Space) (hIK : ∀ x, (IK x).val = I x.val)
    (W : Stable R (hcModule R V)) :
    IsGKSubmodule (hcModule R V).compactAction (hcModule R V).lieAction (W.val.map IK) := by
  have h := harishChandraTwistIntertwining R θ θK D₀ D hθK hExp hD V.toFrechet
    (harishChandraKAction R _) (harishChandraLieAction R _)
    (isHarishChandraModuleOf_harishChandra R _) I IK hI hIK
  constructor
  · rintro k _ ⟨x, hx, rfl⟩
    exact ⟨_, W.prop.1 (θK k) x hx, h.1 k x⟩
  · rintro X _ ⟨x, hx, rfl⟩
    exact ⟨_, W.prop.2 (D X) x hx, h.2 X x⟩

omit [IsTopologicalGroup G] in
private theorem twistedTrace_unique {V : HilbertRepresentation.{v, w} G} {H : Subgroup G}
    [MeasurableSpace H] [BorelSpace H] {μ : Measure H} {f : G → ℂ}
    {I : V.Space →L[ℂ] V.Space} {a b : ℂ}
    (ha : HasTwistedTraceOn V.action H μ f I a) (hb : HasTwistedTraceOn V.action H μ f I b) :
    a = b := by
  obtain ⟨A, _, hA, ha⟩ := ha
  obtain ⟨B, _, hB, hb⟩ := hb
  have heq : A = B := ContinuousLinearMap.ext fun x => (ha x).2.trans (hb x).2.symm
  rw [← hA, ← hB, heq]

omit [IsTopologicalGroup G] in
private theorem twistedTrace_zero_of_subsingleton (V : HilbertRepresentation.{v, w} G)
    [Subsingleton V.Space] (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) (f : G → ℂ) (I : V.Space →L[ℂ] V.Space) :
    HasTwistedTraceOn V.action H μ f I 0 := by
  obtain ⟨A, hA, ht, hact⟩ := hasTraceOn_zero_of_subsingleton V.action H μ f
  exact ⟨A, hA, ht, fun x => ⟨(hact (I x)).1, (Subsingleton.elim _ _).trans (hact (I x)).2⟩⟩

omit [IsTopologicalGroup G] in
private theorem inverse_twist_covariance (V : HilbertRepresentation.{v, w} G) (θ : G →* G)
    (hθ : Function.Involutive θ) (I : V.Space →L[ℂ] V.Space)
    (hI : ∀ g x, I (V.action g x) = V.action (θ g) (I x)) (g : G) (x : V.Space) :
    I (V.action (θ g) x) = V.action g (I x) := by
  rw [hI, hθ g]

set_option maxHeartbeats 600000 in
theorem twistedTraceFiniteLength : TwistedTraceFiniteLengthStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R θ θK D₀ D hθ hθK hExp hD H₁ H₂ hKH₁ hKH₂
    _ _ _ _ μ₁ μ₂ _ _ _ _ f₁ f₂ hf₁ hfc₁ hfg₁ hf₂ hfc₂ hfg₂
  dsimp only
  intro hSimple V hadm hlength I hI
  classical
  let X := hcModule R V
  let CommonTrace (Q : HilbertRepresentation.{v, w} G) (B : Q.Space →L[ℂ] Q.Space) :=
    ∃ c : ℂ, HasTwistedTraceOn Q.action H₁ μ₁ f₁ B c ∧
      HasTwistedTraceOn Q.action H₂ μ₂ f₂ B c
  let CompareOver (W : Stable R X) : Prop :=
    ∀ (Q : HilbertRepresentation.{v, w} G) (p : X.Space →ₗ[ℂ] (hcModule R Q).Space),
      X.IsIntertwiner (hcModule R Q) p → Function.Surjective p → p.ker = W.val →
      IsAdmissibleLC Q.action R.maximalCompact →
      ∀ (B : Q.Space →L[ℂ] Q.Space),
        (∀ g x, B (Q.action g x) = Q.action (θ g) (B x)) →
        Function.Involutive B → CommonTrace Q B
  have hXlength : X.HasFiniteLength := hlength
  have hcompare (W : Stable R X) : CompareOver W := by
    induction W using hXlength.2.induction with
    | ind W ih =>
      intro Q p hp hpSurj hpKer hadmQ B hB hB₂
      let Y := hcModule R Q
      let pull := stableComap R p hp
      have hYlength : Y.HasFiniteLength := hasFiniteLength_of_strictMono R pull
        (fun W₁ W₂ h => (Submodule.comap_lt_comap_iff_of_surjective hpSurj).2
          (show W₁.val < W₂.val from h)) hXlength
      by_cases hY0 : Nontrivial Y.Space
      swap
      · let : Subsingleton Y.Space := not_nontrivial_iff_subsingleton.mp hY0
        have hHC0 : harishChandraSpace R Q.toFrechet = ⊥ := by
          rw [eq_bot_iff]
          intro x hx
          rw [Submodule.mem_bot]
          exact congrArg Subtype.val (@Subsingleton.elim Y.Space ‹Subsingleton Y.Space› ⟨x, hx⟩ 0)
        have hQ0 (x : Q.Space) : x = 0 := by
          have hx := dense_harishChandraSpace R Q.toFrechet x
          rw [hHC0, Submodule.bot_coe, closure_singleton] at hx
          exact hx
        let : Subsingleton Q.Space := ⟨fun x y => (hQ0 x).trans (hQ0 y).symm⟩
        exact ⟨0, twistedTrace_zero_of_subsingleton Q H₁ μ₁ f₁ B,
          twistedTrace_zero_of_subsingleton Q H₂ μ₂ f₂ B⟩
      obtain ⟨BK, hBK⟩ := twistPreservesHarishChandraSpace R Q hadmQ θ θK hθK B
        (inverse_twist_covariance Q θ hθ B hB)
      let Candidates := {U : Stable R Y | U ≠ ⊥ ∧ U.val.map BK ≤ U.val}
      have hTop : (⊤ : Stable R Y) ≠ ⊥ := fun h =>
        top_ne_bot (congrArg Subtype.val h : (⊤ : Submodule ℂ Y.Space) = ⊥)
      obtain ⟨U, ⟨hU₀, hUB⟩, hUmin⟩ := hYlength.1.has_min Candidates ⟨⊤, hTop, le_top⟩
      let T : Submodule ℂ Q.Space := U.val.map (harishChandraSpace R Q.toFrechet).subtype
      let S := T.topologicalClosure
      let : CompleteSpace S := T.isClosed_topologicalClosure.completeSpace_coe
      have hQC := isHarishChandraModuleOf_harishChandra R Q.toFrechet
      let hS : ∀ (g : G) (x : Q.Space), x ∈ S → Q.action g x ∈ S :=
        topologicalClosure_map_invariant hadmQ hQC U.val U.prop.1 U.prop.2
      have hSB (x : Q.Space) (hx : x ∈ S) : B x ∈ S := by
        have hTB : Set.MapsTo B (T : Set Q.Space) T := by
          rintro _ ⟨y, hy, rfl⟩
          exact ⟨BK y, hUB ⟨y, hy, rfl⟩, hBK y⟩
        exact hTB.closure B.continuous hx
      let P := Q.invariantSubspace S hS
      let Q' := Q.orthogonalQuotient S hS
      let B₁ := orthogonalCompression S B
      let B₂ := orthogonalCompression Sᗮ B
      have hadmP := Q.isAdmissibleLC_invariantSubspace S hS R.maximalCompact hadmQ
      obtain ⟨hadmQ', q, _, hqSurj, hqKer, hqK, hqL⟩ :=
        harishChandra_orthogonalQuotient_ker_closure R Q hadmQ U.val U.prop.1 U.prop.2
      obtain ⟨j, hj, hjInj, hjRange, hjK, hjL⟩ :=
        harishChandraInvariantSubspace R Q S hS hadmQ
      have hRecover : S.comap (harishChandraSpace R Q.toFrechet).subtype = U.val :=
        topologicalClosure_map_comap_eq hadmQ hQC U.val U.prop.1
      have hjU : j.range = U.val := hjRange.trans hRecover
      obtain ⟨hB₁, hB₁₂⟩ := invariantSubspace_compression_twist Q S hS θ B hB hB₂ hSB
      obtain ⟨hB₂', hB₂₂⟩ := orthogonalQuotient_compression_twist Q S hS θ B hB hB₂ hSB
      obtain ⟨B₁K, hB₁K⟩ := twistPreservesHarishChandraSpace R P hadmP θ θK hθK B₁
        (inverse_twist_covariance P θ hθ B₁ hB₁)
      let Z := hcModule R P
      let push : Stable R Z → Stable R Y := stableMap R (X := Z) (Y := Y) j ⟨hjK, hjL⟩
      have hZlength : Z.HasFiniteLength := hasFiniteLength_of_strictMono R push
        (fun W₁ W₂ h => (Submodule.map_lt_map_iff_of_injective hjInj).2
          (show W₁.val < W₂.val from h)) hYlength
      have hZnonzero : Nontrivial Z.Space := by
        by_contra hn
        let : Subsingleton Z.Space := not_nontrivial_iff_subsingleton.mp hn
        have hj0 : j = 0 := LinearMap.ext fun (x : Z.Space) =>
          (congrArg j (Subsingleton.elim x 0)).trans (map_zero j)
        apply hU₀
        apply Subtype.ext
        change U.val = ⊥
        exact hjU.symm.trans ((congrArg LinearMap.range hj0).trans LinearMap.range_zero)
      have hjB (x : Z.Space) : j (B₁K x) = BK (j x) := by
        apply Subtype.ext
        have hComp : (B₁ x.val).val = B (x.val : S).val :=
          subtype_orthogonalCompression_apply S B (fun y => hSB y y.property) x.val
        exact (hj (B₁K x)).trans ((congrArg (fun y : S => y.val) (hB₁K x)).trans
          (hComp.trans ((congrArg B (hj x)).symm.trans (hBK _).symm)))
      have hPmin (A : Stable R Z) (hA : A.val.map B₁K ≤ A.val) : A = ⊥ ∨ A = ⊤ := by
        by_cases hA₀ : A = ⊥
        · exact Or.inl hA₀
        right
        have hAU : push A ≤ U := by
          change A.val.map j ≤ U.val
          rw [← hjU]
          exact fun y ⟨x, _, heq⟩ => ⟨x, heq⟩
        have hA'₀ : push A ≠ ⊥ := by
          intro heq
          apply hA₀
          apply Subtype.ext
          apply Submodule.map_injective_of_injective hjInj
          exact (congrArg (fun A' : Stable R Y => A'.val) heq).trans (Submodule.map_bot j).symm
        have hA'B : (push A).val.map BK ≤ (push A).val := by
          rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨B₁K x, hA ⟨x, hx, rfl⟩, hjB x⟩
        have hEq : push A = U := eq_of_le_of_not_lt hAU (hUmin (push A) ⟨hA'₀, hA'B⟩)
        apply Subtype.ext
        apply Submodule.map_injective_of_injective hjInj
        exact (congrArg (fun A' : Stable R Y => A'.val) hEq).trans
          (hjU.symm.trans (Submodule.map_top j).symm)
      have hB₁K₂ (x : Z.Space) : B₁K (B₁K x) = x :=
        Subtype.ext ((hB₁K _).trans ((congrArg B₁ (hB₁K x)).trans (hB₁₂ x.val)))
      have hMap := isGKSubmodule_map_twist R P θ θK D₀ D hθK hExp hD B₁
        (inverse_twist_covariance P θ hθ B₁ hB₁) B₁K hB₁K
      have hPTrace : CommonTrace P B₁ := by
        rcases twistedGKLayer Z.compactAction Z.lieAction B₁K hB₁K₂ hMap hZlength.1 hPmin with
          hirr | ⟨A, hCompl⟩
        · exact hSimple P hadmP hirr hZlength B₁ ⟨hB₁, hB₁₂⟩ B₁K hB₁K
        · have hSwap : (A.val.map B₁K).map B₁K ≤ A.val := by
            have heq : B₁K.comp B₁K = LinearMap.id := LinearMap.ext hB₁K₂
            have hMapped : A.val.map (B₁K.comp B₁K) = A.val :=
              (congrArg (fun f : Module.End ℂ Z.Space => A.val.map f) heq).trans
                (Submodule.map_id A.val)
            exact ((Submodule.map_comp B₁K B₁K A.val).symm.trans hMapped).le
          have hTrace := swappedLefschetzTrace R P Z.compactAction Z.lieAction hadmP
            (isHarishChandraModuleOf_harishChandra R _) A.val (A.val.map B₁K) A.prop
            (hMap A) hCompl B₁ B₁K hB₁K le_rfl hSwap
          exact ⟨0, hTrace H₁ hKH₁ μ₁ f₁ hf₁ hfc₁ hfg₁, hTrace H₂ hKH₂ μ₂ f₂ hf₂ hfc₂ hfg₂⟩
      have hpq : X.IsIntertwiner (hcModule R Q') (q.comp p) := by
        constructor
        · intro k x
          change q (p (X.compactAction k x)) = _
          rw [hp.1 k x]
          exact hqK k (p x)
        · intro L x
          change q (p (X.lieAction L x)) = _
          rw [hp.2 L x]
          exact hqL L (p x)
      let W' := stableComap R (X := X) (Y := hcModule R Q') (q.comp p) hpq ⊥
      have hW' : W < W' := by
        have hUgt : (⊥ : Submodule ℂ Y.Space) < U.val :=
          bot_lt_iff_ne_bot.mpr (fun h => hU₀ (Subtype.ext h))
        have hlt : p.ker < U.val.comap p :=
          (Submodule.comap_lt_comap_iff_of_surjective hpSurj).2 hUgt
        have hqComp : W'.val = U.val.comap p := congrArg (Submodule.comap p) hqKer
        change W.val < W'.val
        exact lt_of_eq_of_lt hpKer.symm (lt_of_lt_of_eq hlt hqComp.symm)
      obtain ⟨b, hb₁, hb₂⟩ := ih W' hW' Q' (q.comp p) hpq (hqSurj.comp hpSurj)
        rfl hadmQ' B₂ hB₂' hB₂₂
      obtain ⟨a, ha₁, ha₂⟩ := hPTrace
      obtain ⟨c₁, hc₁⟩ := compactFiniteTwistedTrace Q R.maximalCompact H₁ hKH₁ hadmQ
        μ₁ f₁ hf₁ hfc₁ hfg₁ B
      obtain ⟨c₂, hc₂⟩ := compactFiniteTwistedTrace Q R.maximalCompact H₂ hKH₂ hadmQ
        μ₂ f₂ hf₂ hfc₂ hfg₂ B
      have hAdd₁ := twistedTraceAdditivity H₁ μ₁ f₁ Q.action B S
        (fun g x => hS g x x.property) (fun x => hSB x x.property) P.action Q'.action
        (Q.invariantSubspace_action_eq_compression S hS) (Q.orthogonalQuotient_action S hS) c₁ hc₁
      have hAdd₂ := twistedTraceAdditivity H₂ μ₂ f₂ Q.action B S
        (fun g x => hS g x x.property) (fun x => hSB x x.property) P.action Q'.action
        (Q.invariantSubspace_action_eq_compression S hS) (Q.orthogonalQuotient_action S hS) c₂ hc₂
      obtain ⟨s₁, t₁, hs₁, ht₁, rfl⟩ := hAdd₁
      obtain ⟨s₂, t₂, hs₂, ht₂, rfl⟩ := hAdd₂
      rw [twistedTrace_unique (V := P) hs₁ ha₁, twistedTrace_unique (V := Q') ht₁ hb₁] at hc₁
      rw [twistedTrace_unique (V := P) hs₂ ha₂, twistedTrace_unique (V := Q') ht₂ hb₂] at hc₂
      exact ⟨a + b, hc₁, hc₂⟩
  exact hcompare ⊥ V LinearMap.id ⟨fun _ _ => rfl, fun _ _ => rfl⟩ Function.surjective_id
    LinearMap.ker_id hadm I hI.1 hI.2

end Langlands.RealReductive
