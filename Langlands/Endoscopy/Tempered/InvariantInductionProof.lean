import Langlands.Endoscopy.Tempered.InvariantInductionStatement
import Langlands.Endoscopy.Tempered.OperatorNonvanishingProof
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Whittaker.BruhatHeredityProof
import Langlands.BaseChange.TwistedLocalGroupTransport

/-! # Invariant interpolation and detection on the Weyl-fixed inductions

This file proves `InvariantInductionStatement`. For a finite family of
irreducible admissible representations, a test is first chosen with the
generic indicator as its character values on the family and on its pullbacks
by an involution `c`; its average under `c` keeps these values and is
`c`-invariant. The lemma `invariantOperatorNonvanishing` combines such a test
with `operatorNonvanishing`, `fixesGenericOfWhittaker` and
`genericCoefficient` for a finite family of admissible representations with
one Whittaker line. The theorem `invariantInduction` applies the lemma to the
normalized inductions of the Weyl-fixed Levi classes, after
`Whittaker.bruhatHeredity` has located their Whittaker functionals.
-/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction GenericIntertwining

universe g j v x i z

section
variable {G : Type g} [Group G] (U : Subgroup G) (χ : U →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A nonzero Whittaker functional exists exactly when the space of
Whittaker functionals is nontrivial. -/
private theorem hasLine (ρ : Representation ℂ G V) :
    HasFunctional (N := U) (θ := χ) ρ ↔ Nontrivial (functionals U χ ρ) := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨ℓ, 0, fun h => hℓ (congrArg Subtype.val h)⟩
  · intro h
    obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ ρ)
    exact ⟨ℓ, fun he => hℓ (Subtype.ext he)⟩

variable [TopologicalSpace G]

/-- Pulling a representation back along an automorphism `c` that restricts
to a `χ`-preserving automorphism `d` of `U` leaves its Whittaker functionals
unchanged. -/
private theorem sameFunctionals (ρ : Representation ℂ G V) (c : G ≃ₜ* G) (d : U ≃* U)
    (hc : ∀ u : U, c u = (d u : G)) (hd : ∀ u : U, χ (d u) = χ u) :
    functionals U χ (ρ.comp c.toMonoidHom) = functionals U χ ρ := by
  ext ℓ
  change (∀ u : U, ∀ v, ℓ (ρ (c u) v) = (χ u : ℂ) * ℓ v) ↔ _
  constructor
  · intro h u v
    obtain ⟨u, rfl⟩ := d.surjective u
    rw [hd, ← hc]
    exact h u v
  · intro h u v
    rw [hc]
    exact (h (d u) v).trans (by rw [hd])

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- The generic indicator is constant on each representation class in the enlarged list. -/
private theorem interpolate {F : Type i} [Fintype F] {W : F → Type v}
    [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)] (ρ : ∀ a, Representation ℂ G (W a))
    (ha : ∀ a, IsAdmissible (ρ a)) (hi : ∀ a, (ρ a).IsIrreducible) :
    ∃ f : SchwartzBruhat G, ∀ a, Character.distribution μ (ρ a) (ha a) f =
      if Nontrivial (functionals U χ (ρ a)) then 1 else 0 := by
  let E : Setoid F :=
    { r := fun a b => Nonempty ((ρ a).Equiv (ρ b))
      iseqv := ⟨fun a => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩ }
  let _ : Fintype (Quotient E) := Fintype.ofFinite _
  have hp : Pairwise fun a b : Quotient E => ¬ Nonempty ((ρ a.out).Equiv (ρ b.out)) := by
    intro a b hab he
    exact hab ((Quotient.out_eq a).symm.trans
      ((Quotient.sound (s := E) he).trans (Quotient.out_eq b)))
  obtain ⟨f, hf⟩ := BaseChange.exists_twistedDistribution_test_values μ (MulEquiv.refl G)
    (BaseChange.exists_compact_openSubgroup_symm_mem (MulEquiv.refl G) continuous_id
      1 Nat.one_pos (fun _ => rfl))
    (fun a : Quotient E => ρ a.out) (fun a => ha a.out) (fun a => hi a.out)
    hp (fun _ => 1) (fun _ _ => rfl) (fun _ => Function.injective_id)
    (fun a => if Nontrivial (functionals U χ (ρ a.out)) then 1 else 0)
  refine ⟨f, fun a => ?_⟩
  let q := Quotient.mk E a
  obtain ⟨e⟩ : Nonempty ((ρ q.out).Equiv (ρ a)) := Quotient.mk_out (s := E) a
  have hg := (hasLine U χ (ρ q.out)).symm.trans
    ((hasFunctional_iff_of_equiv e).trans (hasLine U χ (ρ a)))
  have hh := hf q
  rw [BaseChange.twistedDistribution_one, Character.distribution_eq_of_equivariant μ
    (ρ q.out) (ha _) (ρ a) (ha _) e.toLinearEquiv e.toIntertwiningMap.isIntertwining, hg] at hh
  exact hh

/-- The family is enlarged by the pullbacks along `c`, a test with the generic
indicators as character values on the enlarged family is chosen, and the test
is averaged under `c`. -/
private theorem invariantTest {F : Type i} [Fintype F] {W : F → Type v}
    [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)] (ρ : ∀ a, Representation ℂ G (W a))
    (ha : ∀ a, IsAdmissible (ρ a)) (hi : ∀ a, (ρ a).IsIrreducible)
    (c : G ≃ₜ* G) (d : U ≃* U) (hinv : Function.Involutive c) (hp : MeasurePreserving c μ μ)
    (hc : ∀ u : U, c u = (d u : G)) (hd : ∀ u : U, χ (d u) = χ u) :
    ∃ f : SchwartzBruhat G, (∀ x, f (c x) = f x) ∧ outerAverage c f = f ∧
      ∀ a, Character.distribution μ (ρ a) (ha a) f =
        if Nontrivial (functionals U χ (ρ a)) then 1 else 0 := by
  let τ : ∀ a : Bool × F, Representation ℂ G (W a.2) := fun a =>
    if a.1 then (ρ a.2).comp c.toMonoidHom else ρ a.2
  have hτ : ∀ a, IsAdmissible (τ a) := by
    rintro ⟨_ | _, a⟩
    · exact ha a
    · exact isAdmissible_comp_continuousMulEquiv (ρ a) c (ha a)
  have hι : ∀ a, (τ a).IsIrreducible := by
    rintro ⟨_ | _, a⟩
    · exact hi a
    · exact (isIrreducible_comp_continuousMulEquiv_iff (ρ a) c).mpr (hi a)
  obtain ⟨t, ht⟩ := interpolate U χ μ τ hτ hι
  let f := outerAverage c t
  have hsym (x : G) : c.symm x = c x := c.injective ((c.apply_symm_apply x).trans (hinv x).symm)
  have hfix (x : G) : f (c x) = f x := by
    change (2 : ℂ)⁻¹ * (t (c x) + t (c.symm (c x))) = (2 : ℂ)⁻¹ * (t x + t (c.symm x))
    rw [c.symm_apply_apply, hsym, add_comm]
  refine ⟨f, hfix, ?_, ?_⟩
  · ext x
    change (2 : ℂ)⁻¹ * (f x + f (c.symm x)) = f x
    rw [hsym, hfix]
    ring
  · intro a
    have h0 : Character.distribution μ (ρ a) (ha a) t =
        if Nontrivial (functionals U χ (ρ a)) then 1 else 0 := ht (false, a)
    have h1 := BaseChange.distribution_comp_equiv c μ (ρ a) (ha a) (hτ (true, a)) t
    have h2 : Character.distribution μ ((ρ a).comp c.toMonoidHom) (hτ (true, a)) t =
        if Nontrivial (functionals U χ ((ρ a).comp c.toMonoidHom)) then 1 else 0 := ht (true, a)
    simp only [hp.map_eq] at h1
    rw [sameFunctionals U χ (ρ a) c d hc hd] at h2
    rw [show f = outerAverage c t from rfl, outerAverage, map_smul, map_add, ← h1, h2, h0,
      smul_eq_mul]
    ring
end

/-- The finite-family form of the invariant test: for a finite family of
admissible representations with finite splittings, one Whittaker line in
exactly one member and a surjective operator on that member, a `c`-invariant
test fixed by `outerAverage c` interpolates the generic indicators, and the
operator sum at it is the nonzero eigenvalue on every Whittaker functional. -/
theorem invariantOperatorNonvanishing {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (U : Subgroup G) (χ : U →* ℂˣ) {J : Type j} [Fintype J]
    {X : J → Type z} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    (Y : ∀ b, Representation ℂ G (X b)) (hY : ∀ b, IsAdmissible (Y b))
    (T : ∀ b, (Y b).IntertwiningMap (Y b)) (Δ : ∀ b, Splitting.{g,z,x,i} (Y b))
    (b₀ : J) (hdim : Module.finrank ℂ (functionals U χ (Y b₀)) = 1)
    (ho : ∀ b, b ≠ b₀ → ¬ Nontrivial (functionals U χ (Y b)))
    (hsur : Function.Surjective (T b₀))
    (c : G ≃ₜ* G) (d : U ≃* U) (hinv : Function.Involutive c) (hp : MeasurePreserving c μ μ)
    (hc : ∀ u : U, c u = (d u : G)) (hd : ∀ u : U, χ (d u) = χ u) :
    ∃ f : SchwartzBruhat G, (∀ x, f (c x) = f x) ∧ outerAverage c f = f ∧
      operatorSum μ Y hY T f ≠ 0 ∧
      (∀ a, theta μ Δ a f = if Generic Δ U χ a then 1 else 0) ∧
      ∀ b, ∀ Ω : functionals U χ (Y b),
        Ω.val.comp (T b).toLinearMap = operatorSum μ Y hY T f • Ω.val := by
  obtain ⟨t, ht, _, he⟩ := operatorNonvanishing μ U χ Y hY T Δ b₀ hdim ho hsur
  let e := operatorSum μ Y hY T t
  let S := fun b => e⁻¹ • T b
  have hfix : FixesGeneric S Δ U χ := by
    apply fixesGenericOfWhittaker
    · intro b hb
      rwa [show b = b₀ from by_contra fun h => ho b h hb]
    · intro b hb
      obtain rfl : b = b₀ := by_contra fun h => ho b h hb
      obtain ⟨Ω, hΩ⟩ := exists_ne (0 : functionals U χ (Y b))
      refine ⟨Ω, hΩ, LinearMap.ext fun v => ?_⟩
      have h : Ω.val (T b v) = e • Ω.val v := LinearMap.congr_fun (he Ω) v
      change Ω.val (e⁻¹ • T b v) = Ω.val v
      rw [map_smul, h, inv_smul_smul₀ ht]
  obtain ⟨a, _, htr, _, hsum, _⟩ := genericCoefficient μ U χ Y hY S Δ b₀ hdim ho hfix
  obtain ⟨f, hfc, hav, hf⟩ := invariantTest U χ μ (fun a : Occ Δ => (Δ a.1).rep a.2)
    (fun a => (Δ a.1).adm a.2) (fun a => (Δ a.1).irr a.2) c d hinv hp hc hd
  have hθ : ∀ b, theta μ Δ b f = if Generic Δ U χ b then 1 else 0 := hf
  have hval : operatorSum μ Y hY S f = 1 := by
    simp only [htr, hθ, mul_ite, mul_one, mul_zero]
    exact hsum
  have hscale : operatorSum μ Y hY S = e⁻¹ • operatorSum μ Y hY T := by
    rw [operatorSum, operatorSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ =>
      BaseChange.twistedDistribution_smul μ (Y b) (hY b) e⁻¹ (T b).toLinearMap
  rw [hscale, LinearMap.smul_apply, smul_eq_mul] at hval
  have heq : operatorSum μ Y hY T f = e := by
    rw [← mul_inv_cancel_left₀ ht (operatorSum μ Y hY T f), hval, mul_one]
  refine ⟨f, hfc, hav, heq.symm ▸ ht, hθ, fun b Ω => ?_⟩
  rw [heq]
  by_cases h : b = b₀
  · subst b
    exact he Ω
  · have h0 : Ω = 0 := by_contra fun hn => ho b h ⟨Ω, 0, hn⟩
    rw [h0]
    simp

/-- The intertwining map underlying an equivalence is surjective. -/
private theorem ontoEquiv {G : Type*} [Group G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {σ : Representation ℂ G W} (e : π.Equiv σ) :
    Function.Surjective e.toIntertwiningMap := e.toLinearEquiv.surjective

/-- Bruhat heredity identifies the unique generic line on the fixed inductions,
and `invariantOperatorNonvanishing` applies to them. -/
theorem invariantInduction : InvariantInductionStatement.{g,j,v,x,i} := by
  intro G _ _ _ _ _ _ _ _ μ _ P w U χ Uₘ χₘ J _ ρ hp hu hc hl hχ hgeom hs hm
    hgen hfixed I π Y hY R A Δ hsurj T op c d hinv hμ hU hd
  have heredity (b : I) :
      Nonempty (functionals Uₘ χₘ (π b) ≃ₗ[ℂ] functionals U χ (Y b)) :=
    Whittaker.bruhatHeredity P.P U P.split.projection P.half χ Uₘ χₘ (π b)
      hp hu hc hl hχ hgeom (hs b.val)
  obtain ⟨b, hb, huniq⟩ := hgen
  let b₀ : I := ⟨b, hfixed b hb⟩
  have hdim : Module.finrank ℂ (functionals U χ (Y b₀)) = 1 :=
    (heredity b₀).some.finrank_eq.symm.trans (hm b hb)
  have hother : ∀ b', b' ≠ b₀ → ¬ Nontrivial (functionals U χ (Y b')) := by
    intro b' hne h
    exact hne (Subtype.ext (huniq b'.val ((heredity b').some.toEquiv.nontrivial_congr.mpr h)))
  have hmap : Function.Surjective (P.map (A b₀)) := by
    unfold Parabolic.map
    apply ontoEquiv
  have hT : Function.Surjective (T b₀) := hmap.comp (hsurj b₀ hb)
  exact invariantOperatorNonvanishing μ U χ Y hY T Δ b₀ hdim hother hT c d hinv hμ hU hd

end Langlands.Endoscopy.Tempered
