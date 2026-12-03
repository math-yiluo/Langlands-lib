import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Separating families of characters of a finite abelian quotient

Let `K` be a finite-index normal subgroup that contains every commutator of `G`, so that
`G ⧸ K` is a finite abelian group. Let `ψ` be a group homomorphism taking values in the complex
characters of `G` that are trivial on `K`. If the common kernel of the characters in the image
of `ψ` is `K`, then every character of `G` trivial on `K` belongs to that image. This follows
from the duality between subgroups of `G ⧸ K` and subgroups of its character group.
-/

noncomputable section

namespace Langlands.CharacterSeparation

universe uG uY

variable {G : Type uG} [Group G] (K : Subgroup G) [K.Normal]

/-- The quotient by a normal subgroup containing every commutator is commutative. -/
abbrev quotientCommGroup (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K) : CommGroup (G ⧸ K) :=
  { QuotientGroup.Quotient.group K with
    mul_comm := by
      rintro ⟨x⟩ ⟨y⟩
      change (QuotientGroup.mk (x * y) : G ⧸ K) = QuotientGroup.mk (y * x)
      rw [QuotientGroup.eq]
      have h := hcomm y⁻¹ x⁻¹
      simpa [mul_assoc] using h }

/-- A subgroup of the character group of a finite abelian group whose common kernel is trivial
is the whole character group. -/
theorem eq_top_of_forall_eq_one {Q : Type uG} [CommGroup Q] [Finite Q]
    (Φ : Subgroup (Q →* ℂˣ)) (hΦ : ∀ q : Q, (∀ φ ∈ Φ, φ q = 1) → q = 1) : Φ = ⊤ := by
  have : NeZero ((Monoid.exponent Q : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Monoid.exponent_ne_zero_of_finite)⟩
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom Q ℂ
  have hbot : e.symm (OrderDual.toDual Φ) = ⊥ := by
    ext q
    rw [CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff, Subgroup.mem_bot]
    exact ⟨hΦ q, fun h φ _ => by rw [h, map_one]⟩
  have h1 : OrderDual.toDual Φ = e ⊥ := by
    rw [← hbot, OrderIso.apply_symm_apply]
  have h2 : Φ = OrderDual.ofDual (e ⊥) := by
    rw [← h1, OrderDual.ofDual_toDual]
  rw [eq_top_iff]
  intro φ _
  rw [h2, CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff]
  intro g hg
  rw [Subgroup.mem_bot] at hg
  rw [hg, map_one]

variable [K.FiniteIndex]

/-- Let `K` be a normal subgroup of finite index of `G` containing every commutator, and let
`ψ` be a homomorphism from a group `Y` to the characters of `G` that are trivial on `K`. If an
element of `G` on which every `ψ y` is trivial lies in `K`, then every character of `G` trivial
on `K` is some `ψ y`. -/
theorem exists_eq_of_separating (hcomm : ∀ x y : G, x * y * x⁻¹ * y⁻¹ ∈ K)
    {Y : Type uY} [Group Y] (ψ : Y →* G →* ℂˣ) (hψK : ∀ y, K ≤ (ψ y).ker)
    (hsep : ∀ x : G, (∀ y, ψ y x = 1) → x ∈ K) (χ : G →* ℂˣ) (hχ : K ≤ χ.ker) :
    ∃ y, ψ y = χ := by
  classical
  let : CommGroup (G ⧸ K) := quotientCommGroup K hcomm
  let lift : (G →* ℂˣ) → (G ⧸ K →* ℂˣ) := fun φ =>
    if h : K ≤ φ.ker then QuotientGroup.lift K φ h else 1
  have hlift : ∀ φ : G →* ℂˣ, K ≤ φ.ker → ∀ x : G,
      lift φ (QuotientGroup.mk x) = φ x := by
    intro φ hφ x
    simp only [lift, dite_eq_left hφ]
    rfl
  let Ψ : Y →* (G ⧸ K →* ℂˣ) :=
    { toFun := fun y => lift (ψ y)
      map_one' := by
        refine MonoidHom.ext fun q => ?_
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hlift _ (hψK 1), map_one]
        rfl
      map_mul' := by
        intro y y'
        refine MonoidHom.ext fun q => ?_
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        rw [hlift _ (hψK _), map_mul, MonoidHom.mul_apply, MonoidHom.mul_apply,
          hlift _ (hψK _), hlift _ (hψK _)] }
  have htop := eq_top_of_forall_eq_one Ψ.range (by
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    apply hsep x
    intro y
    have h := hq (Ψ y) ⟨y, rfl⟩
    change lift (ψ y) (QuotientGroup.mk x) = 1 at h
    rwa [hlift _ (hψK y)] at h)
  obtain ⟨y, hy⟩ : lift χ ∈ Ψ.range := by
    rw [htop]
    exact Subgroup.mem_top _
  refine ⟨y, ?_⟩
  ext x
  have h := congrArg (fun φ : G ⧸ K →* ℂˣ => (φ (QuotientGroup.mk x) : ℂ)) hy
  change (lift (ψ y) (QuotientGroup.mk x) : ℂ) = (lift χ (QuotientGroup.mk x) : ℂ) at h
  rwa [hlift _ (hψK y), hlift _ hχ] at h

end Langlands.CharacterSeparation
