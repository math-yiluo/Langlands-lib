import Langlands.Endoscopy.Tempered.SignedOuterNormalizationStatement
import Langlands.Endoscopy.Tempered.SignedLeviWhittakerProof
import Langlands.Endoscopy.Tempered.ShiftedRealizationProof
import Langlands.Endoscopy.Tempered.OuterJacquetTest

/-! # The exceptional normalization of the signed table self-map

The shifted Levi operator fixes the inducing Whittaker functional, so it
defines an equivalence realizing the table self-map in the generic model.
The open-cell test of the exceptional equation gives a section on which
the pulled back Jacquet functional is fixed. The dimension bound, two when
the parabolic lies in the identity subgroup and one otherwise, then
determines the action on every Whittaker functional of the class.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open MeasureTheory GenericIntertwining Whittaker
open scoped Classical

universe u v w i g r o a

section Tests
variable {G : Type*} [Group G] {U : Subgroup G} {χ : U →* ℂˣ} {δ : G}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

private def preWhittaker {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    {σ : Representation ℂ G V'} (T : ρ.IntertwiningMap σ) (L : functionals U χ σ) :
    functionals U χ ρ :=
  ⟨L.val.comp T.toLinearMap, fun u x => by
    change L.val (T (ρ u.val x)) = _
    rw [T.isIntertwining]
    exact L.property u (T x)⟩

private theorem onto {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] (T : E →ₗ[ℂ] F)
    (hd : Module.finrank ℂ F ≤ Module.finrank ℂ E) (hi : Function.Injective T) :
    Function.Surjective T :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) hd)).mp hi

private theorem whittakerCoordinates (b : Prop) (hp : Outer.Preserves δ U χ)
    (hδ : ∀ x, ρ δ (ρ δ x) = x) [FiniteDimensional ℂ (functionals U χ ρ)]
    (hd : Module.finrank ℂ (functionals U χ ρ) ≤ if b then 2 else 1)
    (L : functionals U χ ρ) (f : V) (hf : L.val f ≠ 0) (hz : b → L.val (ρ δ f) = 0)
    (ℓ : functionals U χ ρ) :
    ∃ a d : ℂ, (¬ b → d = 0) ∧ ∀ x, ℓ.val x = a * L.val x + d * L.val (ρ δ x) := by
  by_cases hb : b
  · let L' := Outer.pullback hp ρ L
    let T : ℂ × ℂ →ₗ[ℂ] functionals U χ ρ :=
      (LinearMap.snd ℂ ℂ ℂ).smulRight L' + (LinearMap.fst ℂ ℂ ℂ).smulRight L
    have he (z : ℂ × ℂ) (x : V) : (T z).val x = z.2 * L.val (ρ δ x) + z.1 * L.val x := rfl
    have hi : Function.Injective T := by
      intro a c h
      have h₁ := congrArg (fun t : functionals U χ ρ => t.val f) h
      have h₂ := congrArg (fun t : functionals U χ ρ => t.val (ρ δ f)) h
      simp only [he, hδ, hz hb, mul_zero, add_zero, zero_add] at h₁ h₂
      exact Prod.ext (mul_right_cancel₀ hf h₁) (mul_right_cancel₀ hf h₂)
    have hdim : Module.finrank ℂ (functionals U χ ρ) ≤ Module.finrank ℂ (ℂ × ℂ) := by
      simpa [hb, Module.finrank_prod] using hd
    obtain ⟨z,rfl⟩ := onto T hdim hi ℓ
    exact ⟨z.1,z.2,fun h => (h hb).elim,fun x => (he z x).trans (add_comm _ _)⟩
  · let T : ℂ →ₗ[ℂ] functionals U χ ρ := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight L
    have hi : Function.Injective T := by
      intro a c h
      exact mul_right_cancel₀ hf (congrArg (fun t : functionals U χ ρ => t.val f) h)
    have hdim : Module.finrank ℂ (functionals U χ ρ) ≤ Module.finrank ℂ ℂ := by
      simpa [hb] using hd
    obtain ⟨z,rfl⟩ := onto T hdim hi ℓ
    refine ⟨z,0,fun _ => rfl,fun x => ?_⟩
    rw [zero_mul, add_zero]
    rfl

private theorem fixFromTest (b : Prop) (hp : Outer.Preserves δ U χ) (hsq : δ ^ 2 = 1)
    [FiniteDimensional ℂ (functionals U χ ρ)]
    (hd : Module.finrank ℂ (functionals U χ ρ) ≤ if b then 2 else 1)
    (S : ρ.IntertwiningMap ρ) (L : functionals U χ ρ) (f : V)
    (hf : L.val f ≠ 0) (he : L.val f = L.val (S (ρ δ f)))
    (hz : b → L.val (ρ δ f) = 0 ∧ L.val (S f) = 0) (ℓ : functionals U χ ρ) (x : V) :
    ℓ.val (S (ρ δ x)) = ℓ.val x := by
  have hδ (y : V) : ρ δ (ρ δ y) = y := by
    rw [← Module.End.mul_apply, ← map_mul, ← sq, hsq, map_one, Module.End.one_apply]
  have coord := whittakerCoordinates b hp hδ hd L f hf (fun h => (hz h).1)
  obtain ⟨a,d,hd0,ha⟩ := coord (Outer.pullback hp ρ (preWhittaker S L))
  change ∀ y, L.val (S (ρ δ y)) = a * L.val y + d * L.val (ρ δ y) at ha
  have hd' : d = 0 := by
    by_cases h : b
    · have ht := ha (ρ δ f)
      rw [hδ, (hz h).1, (hz h).2, mul_zero, zero_add] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_right hf
    exact hd0 h
  have ha' : a = 1 := by
    have ht := ha f
    rw [← he, hd', zero_mul, add_zero] at ht
    exact mul_right_cancel₀ hf (ht.symm.trans (one_mul _).symm)
  have hL (y) : L.val (S (ρ δ y)) = L.val y := by
    rw [ha y, ha', hd', one_mul, zero_mul, add_zero]
  obtain ⟨p,q,-,hℓ⟩ := coord ℓ
  rw [hℓ, hℓ x, hL, ← S.isIntertwining, hL]

end Tests

private theorem pairedTest {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G] {V : Type r}
    [AddCommGroup V] [Module ℂ V] {H U : Subgroup G} {χ : U →* ℂˣ} {δ : G}
    {P : Parabolic G} {u : Lift P P} {τ : Representation ℂ P.M V}
    {T : (P.ind τ).IntertwiningMap (P.ind (u.act τ))} {ω : Module.Dual ℂ V}
    (hδ : δ ∉ H) (hu : U ≤ H) (hp : Outer.Preserves δ U χ)
    (hdata : OuterEquationData H U χ δ P u τ T ω)
    (A : (u.act τ).Equiv τ) (hω : ω ≠ 0) (hw : ω.comp A.toLinearMap = ω) :
    let S := u.selfMap τ T A
    ∃ (L : functionals U χ (P.ind τ)) (f : P.sections τ),
      L.val f ≠ 0 ∧ L.val f = L.val (S (P.ind τ δ f)) ∧
      (P.P ≤ H → L.val (P.ind τ δ f) = 0 ∧ L.val (S f) = 0) := by
  obtain ⟨-,hs,hP,Q,ε,C,C',q,Λ,Λ',rfl,hl,hl',hq,hm,hd,hc,hk,hΛ,hΛ',he⟩ := hdata
  have hw' : ω.comp A.symm.toLinearMap = ω := by
    ext v
    have h : ω (A (A.symm v)) = ω (A.symm v) := LinearMap.congr_fun hw (A.symm v)
    rw [A.apply_symm_apply] at h
    exact h.symm
  obtain ⟨f,hf,heq,hz⟩ := outerJacquetTest C C' χ P Q ε q hu hδ hl hp hl' hq hm hP hd hc hk
    τ (u.act τ) A.symm ω Λ Λ' hs hω hw' hΛ hΛ'
  let L := preWhittaker (P.map A.symm) Λ
  have hS (y) : L.val (u.selfMap τ T A y) = Λ'.val (ε.left τ y) := by
    have hmap : P.map A.symm (u.selfMap τ T A y) = T y := by
      apply Subtype.ext
      apply Subtype.ext
      funext g
      exact A.symm_apply_apply (P.eval (u.act τ) (T y) g)
    change Λ.val (P.map A.symm (u.selfMap τ T A y)) = _
    rw [hmap]
    exact LinearMap.congr_fun he y
  exact ⟨L, f, hf, heq.trans (hS _).symm, fun hh => ⟨(hz hh).1, (hS f).trans (hz hh).2⟩⟩

private theorem fixInModel {G M : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G] [Group M] [TopologicalSpace M]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {H U : Subgroup G} {χ : U →* ℂˣ} {δ : G}
    {P : ParabolicModel G M} (Z : P.GenericModel) (π : Representation ℂ M V)
    (S : (P.ind π).IntertwiningMap (P.ind π)) (u : Lift Z.D Z.D)
    (T : (Z.D.ind (Z.rep π)).IntertwiningMap (Z.D.ind (u.act (Z.rep π))))
    {ω : Module.Dual ℂ V} (hδ : δ ∉ H) (hsq : δ ^ 2 = 1) (hu : U ≤ H)
    (hp : Outer.Preserves δ U χ) [FiniteDimensional ℂ (functionals U χ (P.ind π))]
    (hd : Module.finrank ℂ (functionals U χ (P.ind π)) ≤ if P.P ≤ H then 2 else 1)
    (hdata : OuterEquationData H U χ δ Z.D u (Z.rep π) T ω)
    (A : (u.act (Z.rep π)).Equiv (Z.rep π)) (hω : ω ≠ 0) (hw : ω.comp A.toLinearMap = ω)
    (hS : ∀ f, u.selfMap (Z.rep π) T A (Z.toD (Z.rep_levi π) f) = Z.toD (Z.rep_levi π) (S f))
    (ℓ : functionals U χ (P.ind π)) (y) : ℓ.val (S (P.ind π δ y)) = ℓ.val y := by
  obtain ⟨Λ,f,hf,heq,hz⟩ := pairedTest hδ hu hp hdata A hω hw
  let t := Z.toD (Z.rep_levi π)
  let g := Z.fromD (Z.rep_levi π) f
  have ht : t g = f := rfl
  have hS' (v) : t (S v) = u.selfMap (Z.rep π) T A (t v) := (hS v).symm
  refine fixFromTest (P.P ≤ H) hp hsq hd S (preWhittaker t Λ) g hf ?_ ?_ ℓ y
  · change Λ.val (t g) = Λ.val (t (S (P.ind π δ g)))
    rw [hS', t.isIntertwining, ht]
    exact heq
  · intro hh
    have hh' : Z.D.P ≤ H := fun x hx => hh ((Z.mem x).mpr hx)
    change Λ.val (t (P.ind π δ g)) = 0 ∧ Λ.val (t (S g)) = 0
    rw [hS', t.isIntertwining, ht]
    exact hz hh'

set_option maxHeartbeats 5500000 in
theorem signedOuterNormalization : SignedOuterNormalizationStatement.{u,v,w,i,g,r,o,a} := by
  intro X _ δ U χ hδ hsq hu hp hdim R p z Y F ht temp ha ecr lifts inv ε₀ prod D pair N ψ N₀ ξ
    hg L hline hfix A η hN hN₀ hdata c ℓ y
  by_cases hnt : Nontrivial (functionals U χ (R.ind p c))
  case neg =>
    have := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim ℓ 0]
    rfl
  rcases hdata c hnt with ⟨Z,u,ω,hω,hu',hJ⟩
  have he : ε₀ ^ 2 = 1 := by
    exact hg.elim (fun h => by rw [h.1, one_pow]) (fun h => h.2.2.2.2.1)
  have hw (b : p.Class) (Ω : functionals A η (R.linear.inducing p b)) :
      Ω.val.comp (R.shifted p z.toWeyl z.s₀ ε₀ b) = Ω.val := by
    obtain ⟨k,hk⟩ := b.property
    have hb : b = D.toSupport k := Subtype.ext hk.symm
    subst b
    exact (signedLeviWhittaker R p Y F ht temp ha ecr lifts inv z ε₀ prod N ψ N₀ ξ hg hline hfix
      A η hN hN₀ k (fun j h => pair j k (congrArg Subtype.val h))).2.2.2 Ω
  obtain ⟨E,hE,hS⟩ := shiftedRealization R p z ε₀ he c Z u hu'
  have : FiniteDimensional ℂ (functionals U χ (R.ind p c)) := (hdim c).1
  exact fixInModel Z.model (R.linear.inducing p c) (R.selfMap p z c) u
    (u.normalizedOperator _ (Z.family _) (Z.scalar z.toWeyl)) hδ hsq hu hp (hdim c).2 hJ E hω
    (by rw [hE]
        exact hw c ω) hS ℓ y

end Langlands.Endoscopy.Tempered
