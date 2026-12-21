import Langlands.Endoscopy.Tempered.ResidualGenericOrbitsStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityProof
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Representation.Whittaker.Transport

/-! # Genericity across the summands of a residual restriction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Whittaker FiniteIndexRestriction

universe u v w i g r o j t p

section Restriction

variable {G : Type*} [Group G] {H : Subgroup G} [TopologicalSpace H]
    {X : Type*} [AddCommGroup X] [Module ℂ X] {π : Representation ℂ G X}
    (S : Splitting (π.comp H.subtype))

private theorem exists_nonzero_inclusion (k : S.I) : ∃ v, S.inc k v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne_zero _ (S.irr k)
  refine ⟨v, fun h => hv ?_⟩
  rw [← S.retract k v, h, map_zero]

/-- Any nonzero linear map detects a translate of a vector in any given summand. -/
private theorem exists_detected_translate (hπ : π.IsIrreducible) (k : S.I)
    {Y : Type*} [AddCommGroup Y] [Module ℂ Y] (F : X →ₗ[ℂ] Y) (hF : F ≠ 0) :
    ∃ (y : G) (v : S.V k), F (π y (S.inc k v)) ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_nonzero_inclusion S k
  by_contra! hz
  apply hF
  rw [← LinearMap.ker_eq_top, eq_top_iff, ← span_orbit_eq_top π hπ hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  exact hz y v

/-- Only the inclusion of the conjugated datum in the original one is needed. -/
private theorem propagate_functional (hπ : π.IsIrreducible) (U : Subgroup H) (χ : U →* ℂˣ)
    (hrep : ∀ y : G, ∃ (e : G) (h : H), y = e * h ∧
      ∀ u : U, ∃ u' : U, χ u' = χ u ∧ e * (u.val : G) = (u'.val : G) * e)
    (k l : S.I) (hk : HasFunctional (N := U) (θ := χ) (S.rep k)) :
    HasFunctional (N := U) (θ := χ) (S.rep l) := by
  obtain ⟨F, hF⟩ := hk.of_surjective (S.proj k) (fun v => ⟨S.inc k v, S.retract k v⟩)
  obtain ⟨y, v, hy⟩ := exists_detected_translate S hπ l F.val hF
  obtain ⟨e, h, rfl, he⟩ := hrep y
  have inc (a : H) (z : S.V l) : S.inc l (S.rep l a z) = π (a : G) (S.inc l z) :=
    Representation.IntertwiningMap.isIntertwining _ _ (S.inc l) a z
  refine ⟨⟨F.val ∘ₗ π e ∘ₗ (S.inc l).toLinearMap, ?_⟩, ?_⟩
  · intro u z
    obtain ⟨u', hχ, hu⟩ := he u
    change F.val (π e (S.inc l (S.rep l u.val z))) = (χ u : ℂ) * F.val (π e (S.inc l z))
    rw [inc, ← Module.End.mul_apply, ← map_mul, hu, map_mul, Module.End.mul_apply, ← hχ]
    exact F.property u' _
  · intro hz
    apply hy
    have hzero := LinearMap.congr_fun hz (S.rep l h v)
    change F.val (π e (S.inc l (S.rep l h v))) = 0 at hzero
    rwa [inc, ← Module.End.mul_apply, ← map_mul] at hzero

/-- An intertwining projection commuting with the second component acts on
all translates as it acts on the original summand. Orthogonality then rules
out any second summand. -/
private theorem subsingleton_of_commuting (hπ : π.IsIrreducible) (ε : G)
    (hcoset : ∀ y : G, y ∈ H ∨ ε * y ∈ H) (hsq : ε ^ 2 = 1)
    (hc : ∀ k v, S.inc k (S.proj k (π ε v)) = π ε (S.inc k (S.proj k v))) :
    Subsingleton S.I := by
  constructor
  intro k l
  by_contra hkl
  let P := (S.inc k).comp (S.proj k)
  have hP : P.toLinearMap ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_nonzero_inclusion S k
    intro hz
    have h := LinearMap.congr_fun hz (S.inc k w)
    change S.inc k (S.proj k (S.inc k w)) = 0 at h
    exact hw ((S.retract k w) ▸ h)
  obtain ⟨y, v, hy⟩ := exists_detected_translate S hπ l P.toLinearMap hP
  have hzero (a : G) (ha : a ∈ H) : P (π a (S.inc l v)) = 0 := by
    have h : P (π a (S.inc l v)) = π a (P (S.inc l v)) :=
      Representation.IntertwiningMap.isIntertwining _ _ P ⟨a, ha⟩ _
    rw [h]
    simp only [P, Representation.IntertwiningMap.comp_apply, S.orthogonal k l hkl, map_zero]
  apply hy
  change P (π y (S.inc l v)) = 0
  rcases hcoset y with h | h
  · exact hzero y h
  · have hy' : y = ε * (ε * y) := by rw [← mul_assoc, ← sq, hsq, one_mul]
    have comm (z : X) : P (π ε z) = π ε (P z) := hc k z
    rw [hy', map_mul, Module.End.mul_apply, comm, hzero _ h, map_zero]

end Restriction

/-- Passing from a set of selected connected representatives to all the tagged
summands preserves genericity within each restriction and triviality of generic
labels. In the outer case the unique generic member remains unique. -/
theorem residualGenericOrbits : ResidualGenericOrbitsStatement.{u,v,w,i,g,r,o,j,t,p} := by
  intro W _ _ K B x hpaired hmf s ε hcomp U χ hrep S J V _ _ ρ tag label htag hequiv
    hlabel P pick hmeet hstrong
  have hirr (b : (B.packet x).Occ) : Representation.IsIrreducible (packetRep B x b) :=
    ((B.packet x).label b).val.exists_eq.choose_spec.choose
  have tagged (b : (B.packet x).Occ) (k : (S b).I) :
      Nontrivial (functionals U χ (ρ (tag b k))) ↔
        HasFunctional (N := U) (θ := χ) ((S b).rep k) := by
    obtain ⟨e⟩ := hequiv b k
    rw [hasFunctional_iff_of_equiv e]
    constructor
    · intro h
      obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ (ρ (tag b k)))
      exact ⟨ℓ, fun hz => hℓ (Subtype.ext hz)⟩
    · rintro ⟨ℓ, hℓ⟩
      exact nontrivial_of_ne ℓ 0 (fun hz => hℓ (congrArg Subtype.val hz))
  have orbit (b : (B.packet x).Occ) (k l : (S b).I) :
      Nontrivial (functionals U χ (ρ (tag b k))) ↔
        Nontrivial (functionals U χ (ρ (tag b l))) := by
    rw [tagged, tagged]
    exact ⟨propagate_functional (S b) (hirr b) U χ hrep k l,
      propagate_functional (S b) (hirr b) U χ hrep l k⟩
  obtain ⟨a₀, hgen, huniq, hone⟩ := hstrong
  refine ⟨orbit, ?_, ?_, ?_⟩
  · intro d hd z
    obtain ⟨b, k, rfl⟩ := htag d
    obtain ⟨l, a, ha⟩ := hmeet b
    have hl := (orbit b k l).mp hd
    rw [ha] at hl
    rw [hlabel, ← hlabel b l, ha, huniq a hl]
    exact hone z
  · intro hε heven
    rcases hcomp with ⟨hn, -⟩ | ⟨-, -, -, -, -, e, -, he, -, heq⟩
    · exact (hn heven).elim
    by_contra hs
    rw [ite_eq_right hs, hε] at heq
    exact he (heq ▸ (B.group x).identity.one_mem)
  · intro hε
    have nat := residualNaturality B x (fun _ _ h => congrArg (B.packet x).pairing (hmf h))
      s ε hcomp
    rcases hcomp with ⟨-, h⟩ | ⟨-, -, -, -, δ, e, hδ, he, he2, heq⟩
    · exact (hε h).elim
    split_ifs at heq
    · exact (hε heq).elim
    rw [heq] at nat
    have coset (y : (B.group x).X) : y ∈ residualGroup B x ∨ e * y ∈ residualGroup B x := by
      by_cases hy : y ∈ (B.group x).identity
      · exact Or.inl hy
      right
      change e * y ∈ (B.group x).identity
      have h : (δ (e * y) : ℂ) = 1 := by simp [hδ, he, hy]
      by_contra hn
      rw [hδ, ite_eq_right hn] at h
      norm_num at h
    have single (b : (B.packet x).Occ) : Subsingleton (S b).I := by
      apply subsingleton_of_commuting (S b) (hirr b) e coset he2
      intro k v
      let f := ((S b).inc k).comp ((S b).proj k)
      have h : f (B.sign x b s • packetRep B x b e v) =
          B.sign x b s • packetRep B x b e (f v) := LinearMap.congr_fun (nat b b f) v
      rw [map_smul] at h
      have hne : B.sign x b s ≠ 0 := by
        rcases hpaired.2 b s with h | h <;> rw [h] <;> norm_num
      exact smul_right_injective _ hne h
    refine ⟨single, pick a₀, hgen, ?_, hone⟩
    intro d hd
    obtain ⟨b, k, rfl⟩ := htag d
    obtain ⟨l, a, ha⟩ := hmeet b
    have heq' := (congrArg (tag b) ((single b).elim k l)).trans ha
    rw [heq'] at hd ⊢
    exact congrArg pick (huniq a hd)

end Langlands.Endoscopy.Tempered
