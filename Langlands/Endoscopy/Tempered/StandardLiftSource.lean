import Langlands.Endoscopy.Tempered.StandardLiftSourceStatement
import Langlands.Endoscopy.Tempered.GLCycleSourceProof
import Langlands.Endoscopy.Tempered.ExtensionDeterminationProof
import Langlands.Representation.Whittaker.MultiplicityOneProof
import Langlands.Representation.RankinSelberg.WhittakerTypeEquivalence
import Langlands.Representation.Clifford.Twist
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker GeneralLinear
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Parameter
open Langlands.Correspondence Langlands.Weil.Local
open scoped Langlands.PadicField.CanonicalLocalField

universe u uP uA v w i g r o a b

private theorem ordinary_ground_surjective {W : Type u} [Group W] [TopologicalSpace W]
    (G : Classification.Index (Quadratic W)) (h : G.extension = none) :
    Function.Surjective (CoTempered.ground G) := by
  cases G with
  | unitary _ _ => cases h
  | _ => exact Function.surjective_id

section
variable {p : ℕ} [hp : Fact p.Prime] (F : PadicField.{u} p)

private theorem ordinary_lClass (x : Key (W := localWeilGroup F) none)
    (φ φ' : LRep .nonarchimedean x.G.Weil x.G.degree)
    (χ χ' : LRep .nonarchimedean (localWeilGroup F) x.G.degree)
    (hp₁ : RepresentsTemperedParameter x.G x.ψ φ)
    (hp₂ : RepresentsTemperedParameter x.G x.ψ φ')
    (hχ : ∀ w y, χ.val (CoTempered.ground x.G w, y) = φ.val (w, y))
    (hχ' : ∀ w y, χ'.val (CoTempered.ground x.G w, y) = φ'.val (w, y)) :
    lClassOf χ = lClassOf χ' := by
  obtain ⟨ψ₁, h₁, _, he₁⟩ := hp₁
  obtain ⟨ψ₂, h₂, _, he₂⟩ := hp₂
  obtain ⟨t, ht⟩ := Quotient.exact (h₁.trans h₂.symm)
  refine Quotient.sound ⟨t, ?_⟩
  rintro ⟨w, y⟩
  obtain ⟨w, rfl⟩ := ordinary_ground_surjective x.G x.field_eq w
  change t * χ.val (CoTempered.ground x.G w, y) = χ'.val (CoTempered.ground x.G w, y) * t
  rw [hχ, hχ', ← he₁, ← he₂]
  exact ht ((w, y), 1)

private theorem standardLift_span (ψ : UnitaryAdditiveCharacter F.Carrier)
    (n : ℕ) (hn : 0 < n) {V : Type r} [AddCommGroup V] [Module ℂ V]
    (I : Representation ℂ (GeneralLinear n F.Carrier) V)
    (ha : IsAdmissible I) (hi : I.IsIrreducible)
    (Ω : functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n) I)
    (hΩ : Ω ≠ 0) :
    ∀ ℓ : functionals (upperUnipotent n F.Carrier) (entrywiseCharacter ψ.complex n) I,
      ∃ c : ℂ, ℓ = c • Ω := by
  cases n with
  | zero => exact absurd hn (lt_irrefl _)
  | succ n =>
    revert Ω
    rw [entrywiseCharacter_eq_standardCharacter]
    intro Ω hΩ ℓ
    exact (multiplicityOne p hp F n V ψ I ha hi Ω ℓ
      (fun h => hΩ (Subtype.ext h))).exists

end

private theorem single_extension_unique {H : Type u} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (θ : H ≃* H) (hc : Continuous θ) (ht : Function.Involutive θ)
    {V : Type b} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ H V)
    (ha : IsAdmissible π) (hi : π.IsIrreducible) (A B : Extension θ π)
    (h : ∀ f, twistedDistribution μ π ha A.toLinearMap f =
      twistedDistribution μ π ha B.toLinearMap f) : A = B := by
  refine extensionDetermination μ θ hc ⟨2, by decide, fun x => ht x⟩
    (fun _ : Unit => π) (fun _ => ha) (fun _ => hi)
    (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim)
    (fun _ => 1) (fun _ => A) (fun _ => B) Set.univ Submodule.span_univ ?_ () one_ne_zero
  intro f _
  simpa [extensionCharacter] using h f

set_option maxHeartbeats 2400000 in
theorem standardLiftSource :
    StandardLiftSourceStatement.{u,uP,uA,v,w,i,g,r,o,a,b} := by
  intro p hp F ψ cGL L G M hbelow D hECR x hn hmem ht hmatch H N χ σ θ _ _ _ _
  have hsmall := ((standardDescent (Quadratic (localWeilGroup F))).2 G M).2 _ hmem
  obtain ⟨e, he, ⟨Ω, T, hT⟩, φ', hp', φ₀', hφ', hGL'⟩ := hbelow x hsmall ht
  have heθ : ∀ h, e (θ h) = (D.gl x).twist (e h) := by
    intro h
    rw [glTwist_one]
    exact he h
  let μ : Measure H := (D.gl x).glGroup.haar.map e.symm
  let _ : μ.IsHaarMeasure := e.symm.isHaarMeasure_map _
  have hμ : μ.map e = (D.gl x).glGroup.haar := by
    unfold μ
    rw [Measure.map_map (show Measurable e from e.continuous.measurable)
      (show Measurable e.symm from e.symm.continuous.measurable),
      show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply, Measure.map_id]
  refine ⟨hsmall, e, μ, inferInstance, hμ, heθ, ?_⟩
  intro φ φ₀ hφp hφ V _ _ π hGL
  let I := standardLiftRep L x e
  obtain ⟨χ₁, h₁, R, hR, ⟨a₁⟩⟩ := hGL
  obtain ⟨χ₂, h₂, S, hS, ⟨a₂⟩⟩ := hGL' hn
  have hclass : lClassOf χ₁ = lClassOf χ₂ :=
    ordinary_lClass F x φ φ' χ₁ χ₂ hφp hp'
      (fun w y => (h₁ _ y).trans (hφ w y).symm)
      (fun w y => (h₂ _ y).trans (hφ' w y).symm)
  obtain ⟨a₀⟩ := (automorphicClassOf_eq_iff F R S).mp (by rw [hR, hS, hclass])
  let b₀ : π.Equiv I := a₁.symm.trans (a₀.trans a₂)
  have hi : π.IsIrreducible := Clifford.isIrreducible_of_equiv a₁ R.property.1
  have ha : IsAdmissible π := isAdmissible_of_equiv a₁ R.property.2
  have hiI : I.IsIrreducible := Clifford.isIrreducible_of_equiv b₀ hi
  have haI : IsAdmissible I := isAdmissible_of_equiv b₀ ha
  have hspan := standardLift_span F ψ _ hn I haI hiI Ω T.nonzero
  have hline : Module.finrank ℂ (functionals N χ I) = 1 := by
    refine finrank_eq_one_iff'.mpr ⟨Ω, T.nonzero, fun ℓ => ?_⟩
    obtain ⟨c, hc⟩ := hspan ℓ
    exact ⟨c, hc.symm⟩
  refine ⟨hi, (functionalsCongr (N := N) (θ := χ) b₀).finrank_eq.trans hline,
    ⟨b₀⟩, ha, ?_⟩
  have hdiag (b' : π.Equiv I) (y) :
      (D.gl x).extension (b' (b'.symm y)) = b' (b'.symm (T.op y)) := by
    rw [b'.apply_symm_apply, b'.apply_symm_apply]
    exact hT y
  constructor
  · intro t hne
    exact .inr ⟨hne, _, _, _, I, b₀.symm.toIntertwiningMap, Ω, T,
      b₀.symm.toLinearEquiv.surjective, hspan,
      .inl ⟨x, e, b₀, rfl, ht, hμ, heθ, hdiag b₀, hmatch, rfl⟩⟩
  have hdesc (b' : π.Equiv I) := principalBlock _ D G M hECR x _ hmem rfl ht σ (one_mul 1)
    μ e hμ heθ π ha b' I b'.symm.toIntertwiningMap b'.symm.toLinearEquiv.surjective
    N χ Ω T hspan (hdiag b')
  obtain ⟨A, _, hfix, htrace⟩ := hdesc b₀
  have htotal := principalMatch_total D x e hmatch
  have hθ : Function.Involutive θ := glTwist_glTwist σ _ (one_mul 1)
  have huniq (B : Extension θ π)
      (hB : ∀ f z, PrincipalMatch D x e f z → twistedDistribution μ π ha B.toLinearMap f = z) :
      B = A := by
    refine single_extension_unique μ θ (continuous_glTwist σ _ _ continuous_id) hθ
      π ha hi B A ?_
    intro f
    obtain ⟨z, hz⟩ := htotal f
    exact (hB f z hz).trans (htrace f z hz).symm
  have hcomm (b' : π.Equiv I) (v : V) : b' (A v) = (D.gl x).extension (b' v) := by
    obtain ⟨B, hq, _, hB⟩ := hdesc b'
    have h := hq (b' v)
    change B (b'.symm (b' v)) = b'.symm (T.op (b' v)) at h
    rw [b'.symm_apply_apply, huniq B hB] at h
    rw [h, b'.apply_symm_apply]
    exact (hT _).symm
  refine ⟨A, hcomm, hfix, ?_, htotal, htrace, huniq⟩
  have hinj : Function.Injective (coefficientMap I Ω) := by
    intro y z h
    apply (modelEquiv I Ω (fun h => T.nonzero (Subtype.ext h))).toLinearEquiv.injective
    exact Subtype.ext h
  intro v
  apply b₀.toLinearEquiv.injective
  change b₀ (A (A v)) = b₀ v
  rw [hcomm, hcomm]
  exact (congrArg (D.gl x).extension (hT (b₀ v))).trans
    ((hT _).trans (T.involutive hθ hinj _))

end Langlands.Endoscopy.Tempered
