import Langlands.Endoscopy.Weighted.TranslationLattice
import Langlands.Endoscopy.Weighted.PrimeOrbit

/-! # Frobenius fixed points on the translation quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TranslationLattice
open Function ActionOrbital

variable {G G' Λ : Type*} [Group G] [Group G'] [Group Λ]
  {H : Subgroup G} {H' : Subgroup G'} {T : Subgroup H} {T' : Subgroup H'}
  {L : TranslationLattice T Λ} {L' : TranslationLattice T' Λ}
  {K : Subgroup G} {K' : Subgroup G'} {n : ℕ}

theorem no_torsion [TopologicalSpace G] (L : TranslationLattice T Λ)
    (hmax : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ T)
    (hn : 0 < n) (l : Λ) (hl : l ^ n = 1) : l = 1 := by
  have hf : IsOfFinOrder (L.ι l) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, hl, map_one]⟩
  apply L.disjoint l
  exact hmax (Subgroup.zpowers (L.ι l)) (Set.finite_coe_iff.mp hf.finite_zpowers).isCompact
    (Subgroup.mem_zpowers _)

/-- Descent of the full space of right cosets, with compatible translations. -/
structure FrobeniusLift (L : TranslationLattice T Λ) (K : Subgroup G)
    (L' : TranslationLattice T' Λ) (K' : Subgroup G') (n : ℕ) where
  σ : Function.End (G' ⧸ K')
  power : σ ^ n = 1
  commute (l : Λ) (x : G' ⧸ K') : σ (L'.trans l • x) = L'.trans l • σ x
  embed : G ⧸ K → G' ⧸ K'
  inj : Injective embed
  equivariant (l : Λ) (x : G ⧸ K) : embed (L.trans l • x) = L'.trans l • embed x
  fixed (x : G ⧸ K) : σ (embed x) = embed x
  onto (x : G' ⧸ K') : σ x = x → ∃ y, embed y = x

namespace FrobeniusLift
variable (D : FrobeniusLift L K L' K' n)

def act : Function.End (L'.Points K') := fun y => L'.project K' (D.σ y.out)

def extend (y : L.Points K) : L'.Points K' := L'.project K' (D.embed y.out)

private theorem project_out (x : L.Points K) : L.project K x.out = x :=
  (L.project_mk K x.out).trans (DoubleCoset.out_eq' x)

theorem act_project (x : G' ⧸ K') : D.act (L'.project K' x) = L'.project K' (D.σ x) := by
  obtain ⟨l, hl⟩ := (L'.project_eq_iff K' _ x).mp (project_out (L'.project K' x))
  exact (L'.project_eq_iff K' _ _).mpr ⟨l, (congrArg D.σ hl).trans (D.commute l _)⟩

theorem extend_project (x : G ⧸ K) : D.extend (L.project K x) = L'.project K' (D.embed x) := by
  obtain ⟨l, hl⟩ := (L.project_eq_iff K _ x).mp (project_out (L.project K x))
  exact (L'.project_eq_iff K' _ _).mpr ⟨l, (congrArg D.embed hl).trans (D.equivariant l _)⟩

theorem act_power : D.act ^ n = 1 := by
  funext y
  obtain ⟨x, rfl⟩ := L'.project_surjective K' y
  have h (k : ℕ) : (D.act ^ k) (L'.project K' x) = L'.project K' ((D.σ ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact (congrArg D.act ih).trans (D.act_project _)
  rw [h, D.power]
  rfl

theorem extend_injective : Injective D.extend := by
  intro y z
  obtain ⟨x, rfl⟩ := L.project_surjective K y
  obtain ⟨u, rfl⟩ := L.project_surjective K z
  rw [D.extend_project, D.extend_project, L.project_eq_iff, L'.project_eq_iff]
  rintro ⟨l, h⟩
  exact ⟨l, D.inj (h.trans (D.equivariant l x).symm)⟩

theorem act_extend (y : L.Points K) : D.act (D.extend y) = D.extend y := by
  obtain ⟨x, rfl⟩ := L.project_surjective K y
  rw [D.extend_project, D.act_project, D.fixed]

variable [TopologicalSpace G']

/-- A fixed translation class consists of fixed cosets. -/
theorem fixed_project (hn : 0 < n) (hs : ∀ g, cosetStabilizer G' H' K' g ≤ T')
    (hmax : ∀ J : Subgroup H', IsCompact (J : Set H') → J ≤ T') (x : G' ⧸ K') :
    D.act (L'.project K' x) = L'.project K' x ↔ D.σ x = x := by
  rw [D.act_project]
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  obtain ⟨l, hl⟩ := (L'.project_eq_iff K' x _).mp h.symm
  have iter (k : ℕ) : (D.σ ^ k) x = L'.trans (l ^ k) • x := by
    induction k with
    | zero => rw [pow_zero l, map_one, one_smul]; rfl
    | succ k ih =>
      rw [pow_succ', pow_succ]
      change D.σ ((D.σ ^ k) x) = _
      rw [ih, D.commute, hl, map_mul, mul_smul]
  have he := L'.free K' hs (l ^ n) x ((iter n).symm.trans (by rw [D.power]; rfl))
  rwa [L'.no_torsion hmax hn l he, map_one, one_smul] at hl

def fixedEquiv (hn : 0 < n) (hs : ∀ g, cosetStabilizer G' H' K' g ≤ T')
    (hmax : ∀ J : Subgroup H', IsCompact (J : Set H') → J ≤ T') :
    L.Points K ≃ fixedPoints D.act := by
  refine Equiv.ofBijective (fun x => ⟨D.extend x, D.act_extend x⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => D.extend_injective (congrArg Subtype.val h)
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := L'.project_surjective K' y
    obtain ⟨z, rfl⟩ := D.onto x ((D.fixed_project hn hs hmax x).mp hy)
    exact ⟨L.project K z, Subtype.ext (D.extend_project z)⟩

private theorem support_error {X Y : Type*} {σ : Function.End Y} {ℓ r : ℕ}
    {B : Submodule ℤ ℂ} (hp : ℓ.Prime) (hs : σ ^ (ℓ ^ r) = 1)
    (e : X ≃ fixedPoints σ) (v : X → ℝ) (w : Y → ℝ)
    [Fintype (support v)] [Fintype (support w)]
    (hw : ∀ y, w (σ y) = w y) (he : ∀ x, v x = w (e x).val)
    (hb : ∀ y, (w y : ℂ) ∈ B) :
    ∃ b ∈ B, (∑ y : support w, (w y.val : ℂ)) - (∑ x : support v, (v x.val : ℂ)) = ℓ • b := by
  let τ : Function.End (support w) := fun y =>
    ⟨σ y.val, by rw [mem_support, hw]; exact y.property⟩
  have ht (k : ℕ) (y : support w) : ((τ ^ k) y).val = (σ ^ k) y.val := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ']; exact congrArg σ ih
  have ht' : τ ^ (ℓ ^ r) = 1 := by
    funext y
    apply Subtype.ext
    rw [ht, hs]
    rfl
  let f : support v → fixedPoints τ := fun x =>
    ⟨⟨(e x.val).val, by rw [mem_support, ← he]; exact x.property⟩, Subtype.ext (e x.val).property⟩
  have hf : Bijective f := by
    constructor
    · intro x z h
      exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun t => t.val.val) h)))
    · intro y
      obtain ⟨x, hx⟩ := e.surjective ⟨y.val.val, congrArg Subtype.val y.property⟩
      have hm : x ∈ support v := by
        rw [mem_support, he, hx]
        exact y.val.property
      have hv : (e x).val = y.val.val := congrArg Subtype.val hx
      exact ⟨⟨x, hm⟩, Subtype.ext (Subtype.ext hv)⟩
  have : Fact ℓ.Prime := ⟨hp⟩
  let := Fintype.ofFinite (fixedPoints τ)
  rw [Fintype.sum_equiv (Equiv.ofBijective f hf) (fun x => (v x.val : ℂ))
    (fun y => (w y.val.val : ℂ)) (fun x => congrArg Complex.ofReal (he x.val))]
  exact PrimeDescent.weighted_fixed ht' (fun y => (w y.val : ℂ))
    (fun y => congrArg Complex.ofReal (hw y.val)) (fun y => hb y.val)

/-- The congruence on translation classes requires weight compatibility
only on the spaces of cosets before quotienting. -/
theorem error {ℓ r : ℕ} {B : Submodule ℤ ℂ} (D : FrobeniusLift L K L' K' (ℓ ^ r))
    (hp : ℓ.Prime) (hs : ∀ g, cosetStabilizer G' H' K' g ≤ T')
    (hmax : ∀ J : Subgroup H', IsCompact (J : Set H') → J ≤ T')
    (v : L.Points K → ℝ) (w : L'.Points K' → ℝ)
    [Fintype (support v)] [Fintype (support w)]
    (hw : ∀ y, w (L'.project K' (D.σ y)) = w (L'.project K' y))
    (he : ∀ x, v (L.project K x) = w (L'.project K' (D.embed x)))
    (hb : ∀ y, (w (L'.project K' y) : ℂ) ∈ B) :
    ∃ b ∈ B, (∑ y : support w, (w y.val : ℂ)) - (∑ x : support v, (v x.val : ℂ)) = ℓ • b := by
  refine support_error hp D.act_power (D.fixedEquiv (pow_pos hp.pos _) hs hmax) v w ?_ ?_ ?_
  · intro y
    obtain ⟨x, rfl⟩ := L'.project_surjective K' y
    rw [D.act_project, hw]
  · intro y
    change v y = w (D.extend y)
    obtain ⟨x, rfl⟩ := L.project_surjective K y
    rw [D.extend_project, he]
  · intro y
    obtain ⟨x, rfl⟩ := L'.project_surjective K' y
    exact hb x

end FrobeniusLift
end Langlands.Endoscopy.Weighted.TranslationLattice
