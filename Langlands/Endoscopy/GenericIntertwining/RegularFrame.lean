import Langlands.Endoscopy.GenericIntertwining.FrameScalars
import Langlands.Endoscopy.GenericIntertwining.ReflectedEntry

/-! # Specializing classical frames by reflected adjunction -/

noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.CommonClosure Aubert.General ArthurNormalization
open InversionProduct SignedPermutation ClassicalTable Component

universe u v

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D P : Parabolic G}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {K : Subgroup G}

namespace Conjugator

variable {π : ℂ → Representation ℂ D.M V} (ε : Conjugator D P)

/-- Left translation transports flat extensions at every base point. -/
theorem hasFlatExtensions (hε : ε.rep ∈ K) (h : D.toLevi.HasFlatExtensions K π) :
    P.toLevi.HasFlatExtensions K (fun z => ε.toLift.act (π z)) := by
  intro s f
  obtain ⟨F, hF, he⟩ := h s ((ε.left (π s)).symm f)
  refine ⟨fun z => ε.left (π z) (F z), fun z t _ hk => hF z t _ (K.mul_mem (K.inv_mem hε) hk), ?_⟩
  exact (congrArg (ε.left (π s)) he).trans ((ε.left (π s)).apply_symm_apply f)

private theorem transport_extensions (w : Lift D P) {Q : LeviParabolic D.M}
    (j : w.Transports Q P.toLevi) (hw : w.rep ∈ K) (h : Q.HasFlatExtensions K π) :
    P.toLevi.HasFlatExtensions K (fun z => w.act (π z)) :=
  by
    let e (z : ℂ) : (Q.toParabolic.ind (π z)).Equiv (P.ind (w.act (π z))) :=
      j.conjugator.left (π z)
    intro s f
    obtain ⟨F, hF, he⟩ := h s ((e s).symm f)
    refine ⟨fun z => e z (F z), ?_, (congrArg (e s) he).trans ((e s).apply_symm_apply f)⟩
    intro z t g hg
    exact (j.conjugator_left_eval (π z) (F z) g).trans
      ((hF z t _ (K.mul_mem (K.inv_mem hw) hg)).trans (j.conjugator_left_eval (π t) (F t) g).symm)

/-- Translate from the original pullback and undo the exact alignment on
inducing vectors. No compactness of a separate residual lift is required. -/
theorem residualTarget_extensions (w : Lift D D) (hw : w.rep ∈ K)
    (h : w.pullback.HasFlatExtensions K π) :
    D.toLevi.HasFlatExtensions K (fun z => (ε.residual w).act (ε.toLift.act (π z))) := by
  have h' : D.toLevi.HasFlatExtensions K (fun z => w.act (π z)) :=
    transport_extensions w w.transports_pullback hw h
  intro s f
  obtain ⟨F, hF, he⟩ := h' s (D.map ((ε.factor w).align (π s)) f)
  refine ⟨fun z => D.map ((ε.factor w).align (π z)).symm (F z), ?_, ?_⟩
  · have hi (z : ℂ) (v : V) : ((ε.factor w).align (π z)).symm v = v := by
      apply ((ε.factor w).align (π z)).injective
      exact (((ε.factor w).align (π z)).apply_symm_apply v).trans
        ((ε.factor w).correction_one (π z) rfl v).symm
    intro z t g hg
    exact (hi z _).trans ((hF z t g hg).trans (hi t _).symm)
  · refine (congrArg (D.map ((ε.factor w).align (π s)).symm) he).trans ?_
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact ((ε.factor w).align (π s)).symm_apply_apply _

end Conjugator

namespace PairAssembly.WeylWeights

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {w : Lift D P} {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}

/-- Inducing twists along the direction used to evaluate the weight factors. -/
abbrev twists (W : x.WeylWeights w d l k ι η) (π : Representation ℂ D.M V)
    (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ) (z : ℂ) :=
  unramifiedTwist π A q (W.twist z)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem twists_zero (W : x.WeylWeights w d l k ι η) (π : Representation ℂ D.M V)
    (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ) : W.twists π A q 0 = π := by
  have h0 : W.twist 0 = 0 := funext fun i => mul_zero _
  unfold twists unramifiedTwist
  rw [h0]
  ext m v
  change (unramifiedCharacter A q 0 m : ℂ) • π m v = π m v
  rw [unramifiedCharacter_zero, Units.val_one, one_smul]

/-- Unnormalized data on the original frame. The adjunction identity may
be tested at a different accumulation point for each ordered pair. -/
structure ReflectedLine (W : x.WeylWeights w d l k ι η) (K : Subgroup G)
    (π : Representation ℂ D.M V) (A : D.M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ)
    (T : ∀ z, SameLeviFamily D.M (W.twists π A q z))
    (B : LeviParabolic D.M → Type*) [∀ Q, NormedAddCommGroup (B Q)]
    [∀ Q, InnerProductSpace ℂ (B Q)] where
  real : ∀ i, conj (W.direction i) = W.direction i
  opposite : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    W.OppositeWeights Q R
  pairs : ∀ Q ∈ parabolicsWithLevi W.std D.M, ∀ R ∈ parabolicsWithLevi W.std D.M,
    ∀ β ∈ nilradicalWeights W.frame W.L Q.P \ nilradicalWeights W.frame W.L R.P,
      ReflectedPair W.constants.conventions (W.pair β) (W.pair (-β)) (W.cont β) (W.cont (-β))
  height : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.HeightData K A
  meromorphic : SameLeviFamily.MeromorphicOn K (parabolicsWithLevi W.std D.M) (W.twists π A q) T
  plancherel : SameLeviFamily.PlancherelOn (parabolicsWithLevi W.std D.M) (W.twists π A q) T W.normalizer
  embed : ∀ Q ∈ parabolicsWithLevi W.std D.M, Q.toParabolic.sections (W.twists π A q 0) →ₗ[ℂ] B Q
  injective : ∀ Q hQ, Function.Injective (embed Q hQ)
  adjunction : ∀ Q hQ R hR, ∃ a : ℂ, ∃ᶠ z in 𝓝[≠] a, ∀ x y,
    ⟪embed R hR (((height Q hQ).picture π q W.twist).operator ((height R hR).picture π q W.twist)
      (fun t => T t Q R) z x), embed R hR y⟫_ℂ =
    ⟪embed Q hQ x, embed Q hQ (((height R hR).picture π q W.twist).operator
      ((height Q hQ).picture π q W.twist) (fun t => T t R Q) (-conj z) y)⟫_ℂ

namespace ReflectedLine

variable {π : Representation ℂ D.M V} {A : D.M →* _root_.Multiplicative (ι → ℤ)} {q : ℝ}
    {B : LeviParabolic D.M → Type*} [∀ Q, NormedAddCommGroup (B Q)] [∀ Q, InnerProductSpace ℂ (B Q)]
    {W : x.WeylWeights w d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}

/-- Simultaneous normalized specialization, including entries with singular factors at zero. -/
theorem exists_value (c : W.ReflectedLine K π A q T B) :
    ∃ R, SameLeviFamily.IsNormalizedValue K (parabolicsWithLevi W.std D.M)
      (W.twists π A q) T W.normalizer 0 R := by
  refine SameLeviFamily.exists_normalizedValue_unramified (T := T) (E := B)
    π q W.twist (fun _ => analyticAt_const.mul analyticAt_id) c.height c.meromorphic
    (fun Q hQ R hR => W.meromorphic_normalizer Q hQ R hR 0) c.plancherel c.embed c.injective ?_
  intro Q hQ R hR
  obtain ⟨a, ha⟩ := c.adjunction Q hQ R hR
  exact ((c.height Q hQ).picture π q W.twist).adjoint_of_reflection
    ((c.height R hR).picture π q W.twist) _ _ _ _ (c.meromorphic Q hQ R hR)
    (c.meromorphic R hR Q hQ) ha (Eventually.of_forall
      (W.norm_normalizer Q hQ R hR c.real (c.opposite Q hQ R hR) (c.pairs Q hQ R hR))).frequently

variable [MeasurableSpace G] {σ : SignedPermutation m} {s : ℂ}

/-- Specialize from the unnormalized coefficient identity on an accumulating set. -/
theorem ordinary (c : W.ReflectedLine K π A q T B) (y : w.JacquetLine K (W.twists π A q))
    (hw : w.rep ∈ K) (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (hs : s ∈ y.S)
    (hc : ∃ᶠ z in 𝓝[≠] s, ∀ f : D.sections (W.twists π A q z),
      (x.factors.table.coefficients d l z).prod *
        (y.Ωw z).val (w.normalizedOperator (W.twists π A q z) (T z) 1 f) = (y.Ω z).val f) :
    w.WhittakerEquation (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (y.Ω 0) (y.Ωw 0) := by
  obtain ⟨h₁, h₂⟩ := framed_membership w W.source W.target
  exact W.ordinary y hw h hl he (c.meromorphic _ h₁ _ h₂) hs hc c.exists_value

variable [BorelSpace G] {H : Subgroup G} [LocallyCompactSpace H]
    {U : Type*} [AddCommGroup U] [Module ℂ U] {I : Type*} [Fintype I]
    {ε : Conjugator D P} {u₀ : Lift D D}
    {hN : P.N ≤ H} {hP : D.N ≤ H} {hu : (ε.residual u₀).rep ∈ H}
    {τ : I → ℂ → Representation ℂ (part hN).M U}
    [MeasurableSpace (WeylQuotient D.N u₀.pullback.N 1)]
    [BorelSpace (WeylQuotient D.N u₀.pullback.N 1)]
    [MeasurableSpace u₀.domain] [BorelSpace u₀.domain]
    [MeasurableSpace (ε.residual u₀).domain] [BorelSpace (ε.residual u₀).domain]
    [MeasurableSpace (partLift hN hP (ε.residual u₀) hu).domain]
    [BorelSpace (partLift hN hP (ε.residual u₀) hu).domain]

/-- The determinant-minus-one branch. The compact pictures on the original
frame supply the two flat extension properties for the residual operator. -/
theorem projected {W : x.WeylWeights u₀ d l k ι η} {T : ∀ z, SameLeviFamily D.M (W.twists π A q z)}
    (c : W.ReflectedLine K π A q T B)
    {b : (ε.residual u₀).JacquetLine K (fun z => ε.toLift.act (W.twists π A q z))}
    (Y : ProjectedLine b hN hP hu τ) (hε : ε.rep ∈ K) (hk : u₀.rep ∈ K)
    (h : x.Transport σ) (hl : l.Nodup) (he : l.toFinset = inversions σ) (hs : s ∈ b.S)
    {ν : Measure (WeylQuotient D.N u₀.pullback.N 1)} {μ : Measure u₀.domain}
    {m₀ : Measure (ε.residual u₀).domain}
    {n : Measure (partLift hN hP (ε.residual u₀) hu).domain}
    (hq : MeasurePreserving u₀.transports_pullback.quotient ν μ)
    (hpull : MeasurePreserving (ε.quotient u₀) m₀ μ)
    (hm : MeasurePreserving (partQuotient hN hP (ε.residual u₀) hu) m₀ n)
    (hM : IsClosed (P.M : Set G))
    (hc : ∃ᶠ z in 𝓝[≠] s, z ∈ b.S ∧
      D.toLevi.Realizes u₀.pullback (W.twists π A q z) ν (T z D.toLevi u₀.pullback) ∧
      Y.OnSubgroup n z (x.factors.table.coefficients d l z).prod) :
    u₀.ExceptionalEquation ε (W.twists π A q 0) (W.ambientOperator K (W.twists π A q) T)
      (b.Ω 0) (ε.target u₀ (W.twists π A q 0) (b.Ωw 0)) := by
  obtain ⟨h₁, h₂⟩ := framed_membership u₀ W.source W.target
  have X := (c.height _ h₁).picture π q W.twist
  have Z := (c.height _ h₂).picture π q W.twist
  exact W.projected Y hε X.iwasawa hk h hl he (c.meromorphic _ h₁ _ h₂) hs
    (ε.hasFlatExtensions hε X.extensions) (ε.residualTarget_extensions u₀ hk Z.extensions)
    hq hpull hm hM hc c.exists_value

end ReflectedLine
end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
