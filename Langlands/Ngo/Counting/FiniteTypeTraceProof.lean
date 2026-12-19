import Langlands.Ngo.Counting.FiniteTypeTrace
import Langlands.Ngo.Counting.LocalizationProof
import Langlands.Ngo.Counting.DegreeNeutralProof
import Langlands.Ngo.Counting.ComponentAverage
import Langlands.Ngo.Counting.SchemeAverageProof
import Langlands.Ngo.Counting.QuotientTwistsProof
import Langlands.Ngo.Counting.PointCharacterProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.Representation.Finite.CharacterTraceSumProof
import Langlands.CategoryTheory.GroupoidCardinality.Basic
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Character traces for finite type schemes from equivariant localization -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor ActionStabilizer Langlands.FiniteCharacter
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u

section Graded

variable {K : Type*} [Field K] {V : ℤ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- Compute a finitely supported alternating trace on a finite set of degrees. -/
private theorem alternatingTrace_finset (s : Finset ℤ) (hs : ∀ i ∉ s, Subsingleton (V i))
    (T : ∀ i, Module.End K (V i)) :
    (∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace K _ (T i)) =
      ∑ i : s, (-1 : K) ^ i.val.natAbs * LinearMap.trace K _ (T i) := by
  have h : Function.support (fun i : ℤ => (i.negOnePow : ℤ) • LinearMap.trace K _ (T i)) ⊆
      (s : Set ℤ) := by
    intro i hi
    by_contra hn
    have := hs i hn
    apply hi
    simp only [Subsingleton.elim (T i) 0, map_zero, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ h, ← Finset.sum_coe_sort]
  simp only [zsmul_eq_mul, Int.coe_negOnePow]

/-- Restrict the automorphisms to the character spaces once, and compute the
alternating trace of every power there by averaging the twisted traces on the
ambient spaces. -/
private theorem gradedCharacterRestriction [CharZero K] [∀ i, FiniteDimensional K (V i)]
    {B : Type*} [Group B] [Fintype B] (s : Finset ℤ) (hs : ∀ i ∉ s, Subsingleton (V i))
    (ρ : ∀ i, Representation K B (V i)) (κ : B →* Kˣ) (σ : B ≃* B)
    (F : ∀ i, V i ≃ₗ[K] V i) (hκ : ∀ b, κ (σ b) = κ b)
    (hF : ∀ i b v, F i (ρ i b v) = ρ i (σ b) (F i v))
    (W : ∀ i, Submodule K (V i)) (hW : ∀ i, W i = space (ρ i) κ) :
    ∃ R : ∀ i, W i ≃ₗ[K] W i, (∀ i v, (R i v).val = F i v.val) ∧
      ∀ n : ℕ, (∑ b, (κ b : K) * ∑ᶠ i : ℤ, (i.negOnePow : ℤ) •
        LinearMap.trace K _ (ρ i b⁻¹ * (F i).toLinearMap ^ n)) / (Nat.card B : K) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace K _ ((R i).toLinearMap ^ n) := by
  have hsub : ∀ i ∉ s, Subsingleton (W i) := by
    intro i hi
    have := hs i hi
    infer_instance
  obtain rfl : W = fun i => space (ρ i) κ := funext hW
  refine ⟨fun i => restrict (ρ i) κ σ (F i) hκ (hF i), fun i v => rfl, ?_⟩
  intro n
  rw [alternatingTrace_finset s hsub]
  simp_rw [alternatingTrace_finset s hs]
  exact (alternatingTraceSum_restrict (V := fun i : s => V i)
    (fun i => ρ i) κ σ (fun i => F i) (fun i => hF i) (fun i => i.val.natAbs) hκ n).symm

end Graded

/-- For a scheme of finite type over a field the diagonal is quasi-compact, since the
source is a Noetherian space. Its base change cuts out the stabilizer, which is
therefore quasi-compact over the scheme, and so are its geometric fibres. -/
private theorem finiteTypeStabilizers (k : Type u) [Field k]
    (G : CommGroupScheme (Spec (.of k))) [QuasiCompact G.X.hom]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (a : SchemeAction G.toGrp X) :
    HasQuasiCompactGeometricStabilizers k G a := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  have hΔ : QuasiCompact (lift (𝟙 X) (𝟙 X)).left := inferInstance
  have hi : QuasiCompact (pullback.fst (graph a) (lift (𝟙 X) (𝟙 X))).left :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (isPullback_stab_left a).flip hΔ
  have hp : QuasiCompact (stabProj a).left := by
    rw [← stab_fst_left_snd]
    infer_instance
  intro x
  infer_instance

private theorem weight_eq {C : Type*} [Category* C] {K : Type*} {w v : Weight C K}
    (h : ∀ x, w.val x = v.val x) : w = v := by
  cases w
  cases v
  congr
  exact funext h

/-- The component representation supplied by localization restricts geometric
Frobenius to the character space of an invariant component character, and the
alternating traces of all powers of the restriction are the character averages
of the twisted traces in the ambient groups. -/
private theorem characterRestriction {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
    (D : CompactExtension ℓ k) (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (a : SchemeAction G.toGrp X)
    [hB : Fintype (componentGroup k G)]
    (hρ : ∀ i, ∃ ρ : componentGroup k G →* Module.End (PadicAlgCl ℓ) (D.H X i),
      ∀ p, ρ (componentProjection k G p) = D.translation G a i p ∧
        D.F X i * ρ (componentProjection k G p) =
          ρ (componentProjection k G (geometricFrobeniusOnPoints k G.toGrp p)) * D.F X i)
    (t : componentGroup k G → geometricPoints k G)
    (ht : Function.RightInverse t (componentProjection k G))
    (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ)
    (hκ : ∀ p, κ (componentProjection k G (geometricFrobeniusOnPoints k G.toGrp p)) =
      κ (componentProjection k G p)) :
    ∃ F : D.CharacterOperators G a (κ.comp (componentProjection k G)),
      D.IsCharacterFrobenius G a (κ.comp (componentProjection k G)) F ∧
      ∀ n : ℕ, (∑ b, (κ b : PadicAlgCl ℓ) * ∑ᶠ i : ℤ, (i.negOnePow : ℤ) •
          LinearMap.trace (PadicAlgCl ℓ) _ (D.translation G a i (t b)⁻¹ * D.F X i ^ n)) /
          (Nat.card (componentGroup k G) : PadicAlgCl ℓ) =
        D.degreeCharacterTrace G a (κ.comp (componentProjection k G)) F n := by
  classical
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  obtain ⟨hc, _, _, α, _, hα, _⟩ := pointComponents k G
  let φ := α (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  have hφ (p : geometricPoints k G) : c (σ p) = φ (c p) := hα _ p
  have hinv (b : componentGroup k G) : κ (φ b) = κ b := by
    obtain ⟨p, rfl⟩ := hc b
    exact (congrArg κ (hφ p).symm).trans (hκ p)
  let V : ℤ → Type (u + 1) := fun i => D.H X i
  have := D.finite X
  obtain ⟨s, hs⟩ := D.bounded X
  let F : ∀ i, V i ≃ₗ[PadicAlgCl ℓ] V i := fun i =>
    LinearEquiv.ofBijective (D.F X i) (D.bijective X i)
  choose ρ hρ' using hρ
  have hF (i : ℤ) (b : componentGroup k G) (v : V i) :
      F i (ρ i b v) = ρ i (φ b) (F i v) := by
    obtain ⟨p, rfl⟩ := hc b
    have e := (hρ' i p).2
    rw [hφ p] at e
    exact LinearMap.congr_fun e v
  have hW (i : ℤ) : D.characterSpace G a (κ.comp c) i = space (ρ i) κ := by
    refine Eq.trans ?_ (hc.iInf_comp fun b => (ρ i b).eigenspace (κ b : PadicAlgCl ℓ))
    exact iInf_congr fun p => congrArg (fun A : Module.End (PadicAlgCl ℓ) (V i) =>
      A.eigenspace (κ (c p) : PadicAlgCl ℓ)) (hρ' i p).1.symm
  obtain ⟨R, hR, htrace⟩ := gradedCharacterRestriction (V := V) s hs ρ κ φ F hinv hF
    (D.characterSpace G a (κ.comp c)) hW
  refine ⟨R, hR, fun n => Eq.trans ?_ (htrace n)⟩
  refine congrArg (· / (Nat.card (componentGroup k G) : PadicAlgCl ℓ))
    (Finset.sum_congr rfl fun b _ => congrArg ((κ b : PadicAlgCl ℓ) * ·)
      (finsum_congr fun i => ?_))
  have e := (hρ' i (t b)⁻¹).1
  rw [map_inv, ht b] at e
  rw [← e]
  rfl

/-- Both character trace formulas on a finite type scheme follow from the
component representation and the geometric twist counts given by localization. -/
theorem finiteTypeTrace_of_localization (hL : LocalizationStatement.{u}) :
    FiniteTypeTraceStatement.{u} := by
  classical
  intro ℓ _ k _ _ _ _ _ _ D hsep hloc G _ hG X _ _ a
  let := geometricAction k G a
  let c := componentProjection k G
  let σ := geometricFrobeniusOnPoints k G.toGrp
  let τ : Equiv.Perm _ := pointFrobenius k X
  obtain ⟨hρ, hcount⟩ := hL ℓ k D hsep hloc G X a
  obtain ⟨_, f, h, hav1⟩ := schemeAverage.{u,0} k G X a
  let := f
  obtain ⟨hc, _, _, α, _, hα, _⟩ := pointComponents k G
  obtain ⟨t, ht⟩ := hc.hasRightInverse
  let φ := α (FiniteField.geometricFrobenius k (AlgebraicClosure k))
  have hφ (p : geometricPoints k G) : c (σ p) = φ (c p) := hα _ p
  have hpow (n : ℕ) (p : geometricPoints k G) : c ((σ ^ n) p) = (φ ^ n) (c p) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ' φ, MulAut.mul_apply, hφ, ih, MulAut.mul_apply]
  -- The count for each lift gives the finiteness needed for the component average.
  have average (n : ℕ) (hn : 0 < n) :=
    componentAverage.{u,u,u,0} _ _ (σ ^ n) (τ ^ n) (degreeAction k G a n)
      _ (φ ^ n) c (hpow n) t ht (degreeNeutral k G n hn).1 (degreeNeutral k G n hn).2.1
      (fun b => (hcount (t b) n hn).1)
  choose hf hav using average
  refine ⟨⟨hf, fun κ hκ => ?_⟩, ?_⟩
  · have hinv (b : componentGroup k G) : κ (φ b) = κ b := by
      obtain ⟨p, rfl⟩ := hc b
      exact (congrArg κ (hφ p).symm).trans (hκ p)
    have hinvPow (n : ℕ) (b : componentGroup k G) : κ ((φ ^ n) b) = κ b := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', MulAut.mul_apply, hinv, ih]
    obtain ⟨F, hF, htr⟩ := characterRestriction D G a hρ t ht κ hκ
    refine ⟨F, hF, fun n hn => (hav n hn (PadicAlgCl ℓ) κ (hinvPow n)).trans
      (Eq.trans ?_ (htr n))⟩
    exact congrArg (· / (Nat.card (componentGroup k G) : PadicAlgCl ℓ))
      (Finset.sum_congr rfl fun b _ => congrArg ((κ b : PadicAlgCl ℓ) * ·)
        (hcount (t b) n hn).2)
  · obtain ⟨hs, s, e, cl, he, _, hcl⟩ := quotientTwists k G X (finiteTypeStabilizers k G a)
    refine ⟨h.of_equivalence e, hs, cl, fun A => ⟨⟨s A⟩, hcl A⟩, ?_⟩
    intro κ
    have : Finite (componentGroup k G) := Finite.of_fintype _
    obtain ⟨_, _, hchar⟩ := pointCharacter.{u, 0} k G
    obtain ⟨χ, hχ, _⟩ := ((hchar (PadicAlgCl ℓ)ˣ).1 κ).1
    obtain ⟨F, hF, htr⟩ := characterRestriction D G a hρ t ht χ hχ.1
    refine ⟨χ, hχ, F, hF, ?_⟩
    let w := twistWeight σ (pointFrobenius k X) (geometricAction_frobenius k G a) (χ.comp c) hχ.1
    have hw : torsorWeight k G cl κ = w.pullback e.functor := by
      apply weight_eq
      intro A
      obtain ⟨z, hz, hcz⟩ := hcl A (s A)
      change (κ (cl.val A) : PadicAlgCl ℓ) = (χ (c (e.functor.obj A).back.twist) : PadicAlgCl ℓ)
      rw [hcz, (he A).2, ← hz, hχ.2 z]
    rw [hw, weightedCard_pullback e h, hav1 t ht (PadicAlgCl ℓ) χ hχ.1, ← htr 1]
    refine congrArg (· / (Nat.card (componentGroup k G) : PadicAlgCl ℓ))
      (Finset.sum_congr rfl fun b _ => congrArg ((χ b : PadicAlgCl ℓ) * ·) ?_)
    refine Eq.trans ?_ (hcount (t b) 1 Nat.one_pos).2
    change (Nat.card (FixedTwist (t b) τ) : PadicAlgCl ℓ) = Nat.card (FixedTwist (t b) (τ ^ 1))
    rw [pow_one]

/-- Both localized character trace formulas hold for every scheme of finite type. -/
theorem finiteTypeTrace : FiniteTypeTraceStatement.{u} :=
  finiteTypeTrace_of_localization localization

end Langlands.Ngo.Counting
