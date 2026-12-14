import Langlands.Covering.KazhdanPatterson.KPTameSphericalCharacter
import Langlands.Representation.Hecke.CornerDetermination
import Langlands.Representation.Hecke.DoubleCosetSandwich

/-! # Determination by double cosets at fixed central character -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open MeasureTheory Hecke Hecke.HeckeAlgebra.Corner

variable {G Z : Type*} [Group G] [Group Z] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsHaarMeasure]
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {ζ : Z →* G} {χ : Z →* ℂˣ} (hz : ∀ c g, Commute (ζ c) g)

local notation "C" => HeckeAlgebra.Corner μ K hK
local notation "Y" => doubleCoset K hK μ
local notation "U" => K.toSubgroup

/-- The compact corner character takes the specified values on central translations. -/
def HasSphericalCentralCharacter (ζ : Z →* G) (χ : Z →* ℂˣ) (a : C →ₐ[ℂ] ℂ) : Prop :=
  ∀ c, a (Y (ζ c)) = (χ c : ℂ)

variable {a b : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ}

include hz in
theorem HasSphericalCentralCharacter.mul (ha : HasSphericalCentralCharacter μ K hK ζ χ a)
    (c : Z) (g : G) : a (Y (ζ c * g)) = (χ c : ℂ) * a (Y g) := by
  have hn : ζ c ∈ Subgroup.normalizer (U : Set G) :=
    Subgroup.center_le_normalizer _ (Subgroup.mem_center_iff.mpr fun x => (hz c x).symm.eq)
  have he := doubleCoset_mul_mul_of_mem_normalizer K hK μ hn (one_mem _) g
  rw [doubleCoset_one, mul_one, mul_one] at he
  rw [← he, map_mul, ha c]

private theorem bi (g : G) {k l : G} (hk : k ∈ K) (hl : l ∈ K) : Y (k * g * l) = Y g :=
  doubleCoset_eq_of_mem K hK μ ((TestFunction.mem_doubleCosetSet K _ _).mpr ⟨k, hk, l, hl, rfl⟩)

include hz in
/-- To distinguish compact corner characters with a common central character,
it suffices to use the representatives of any spanning system of central cells. -/
theorem sphericalCornerCharacter_ext {I : Type*} (s : I → G) (m : I → ℂ)
    (hs : ∀ φ, IsSphericalHeckeFunction U ζ χ φ →
      φ ∈ Submodule.span ℂ {ψ | ∃ i, IsSphericalCosetFunction U ζ χ (s i) (m i) ψ})
    (ha : HasSphericalCentralCharacter μ K hK ζ χ a)
    (hb : HasSphericalCentralCharacter μ K hK ζ χ b)
    (he : ∀ i : I, a (Y (s i)) = b (Y (s i))) : a = b := by
  classical
  have h (g : G) : a (Y g) = b (Y g) := by
    by_contra hn
    let f := fun x => a (Y x) - b (Y x)
    let φ := fun x => if x ∈ sphericalCell U ζ g then (f x)⁻¹ else 0
    have hφ : IsSphericalHeckeFunction U ζ χ φ := by
      refine ⟨?_, ?_, {g}, ?_⟩
      · intro k hk l hl x
        simp only [φ, f, sphericalCell_mul_mem_iff U hk hl, bi μ K hK x hk hl]
      · intro c x
        simp only [φ, f, sphericalCell_central_mem_iff U hz c,
          ha.mul μ K hK hz, hb.mul μ K hK hz, ← mul_sub, mul_inv, Units.val_inv_eq_inv_val]
        split <;> simp
      · intro x hx
        refine ⟨g, Finset.mem_singleton_self _, ?_⟩
        by_contra hc
        exact hx (ite_eq_right hc)
    have heval (ψ) (hψ : ψ ∈ Submodule.span ℂ
        {ψ | ∃ i, IsSphericalCosetFunction U ζ χ (s i) (m i) ψ}) : ψ g = 0 := by
      induction hψ using Submodule.span_induction with
      | mem ψ hψ =>
        obtain ⟨i, hi⟩ := hψ
        apply hi.2
        rintro ⟨k, hk, l, hl, c, rfl⟩
        apply hn
        rw [mul_assoc k (s i), (hz c (s i)).symm.eq, bi μ K hK _ hk hl,
          ha.mul μ K hK hz, hb.mul μ K hK hz, he]
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul t x _ hx => simp [hx]
    have hx := heval φ (hs φ hφ)
    rw [show φ g = (f g)⁻¹ from ite_eq_left (mem_sphericalCell_self U g), inv_eq_zero] at hx
    exact hn (sub_eq_zero.mp hx)
  ext1 e
  have hm : e ∈ Submodule.span ℂ (Set.range Y) := by rw [span_range_doubleCoset]; trivial
  induction hm using Submodule.span_induction with
  | mem e he => obtain ⟨g, rfl⟩ := he; exact h g
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul t x _ hx => simp [hx]

variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
  (dρ : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)

include hz in
theorem kpSphericalCornerCharacter_central
    (hc : ∀ c v, ρ (ζ c) v = (χ c : ℂ) • v) :
    HasSphericalCentralCharacter μ K hK ζ χ (kpSphericalCornerCharacter μ ρ hρ K hK dρ) := by
  intro c
  have hn : ζ c ∈ Subgroup.normalizer (U : Set G) :=
    Subgroup.center_le_normalizer _ (Subgroup.mem_center_iff.mpr fun x => (hz c x).symm.eq)
  let F := fun f : C => HeckeAlgebra.toTestFunction μ (toHeckeAlgebra μ K hK f)
  have he : F (Y (ζ c)) = TestFunction.leftTranslate (ζ c) (F 1) := by
    ext x
    exact doubleCoset_apply_of_mem_normalizer K hK μ hn x
  have : Nontrivial (fixedVectors ρ U) := Module.nontrivial_of_finrank_eq_succ dρ
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors ρ U)
  apply smul_left_injective ℂ hx
  refine (cornerAction_eq_distribution_smul μ ρ hρ K hK dρ (Y (ζ c)) x).symm.trans ?_
  apply Subtype.ext
  change integratedAction μ ρ hρ.1 (F (Y (ζ c))) x = (χ c : ℂ) • (x : V)
  rw [he, integratedAction_leftTranslate, hc]
  change (χ c : ℂ) • ((cornerAction μ ρ hρ.1 K hK 1 x : fixedVectors ρ U) : V) = _
  rw [map_one, Module.End.one_apply]

variable (τ : Representation ℂ G W) (hτ : IsAdmissible τ)
  (dτ : Module.finrank ℂ (fixedVectors τ K.toSubgroup) = 1)

include hz in
/-- On irreducible representations with a fixed line the same test for
equality of characters gives an equivalence of the representations. -/
theorem equiv_of_sphericalCorner_eq {I : Type*} (s : I → G) (m : I → ℂ)
    (hs : ∀ φ, IsSphericalHeckeFunction U ζ χ φ →
      φ ∈ Submodule.span ℂ {ψ | ∃ i, IsSphericalCosetFunction U ζ χ (s i) (m i) ψ})
    (hi : ρ.IsIrreducible) (hj : τ.IsIrreducible)
    (ha : ∀ c v, ρ (ζ c) v = (χ c : ℂ) • v) (hb : ∀ c v, τ (ζ c) v = (χ c : ℂ) • v)
    (he : ∀ i, kpSphericalCornerCharacter μ ρ hρ K hK dρ (Y (s i)) =
      kpSphericalCornerCharacter μ τ hτ K hK dτ (Y (s i))) :
    Nonempty (ρ.Equiv τ) := by
  have heq := sphericalCornerCharacter_ext μ K hK hz s m hs
    (kpSphericalCornerCharacter_central μ K hK hz ρ hρ dρ ha)
    (kpSphericalCornerCharacter_central μ K hK hz τ hτ dτ hb) he
  have : Nontrivial (fixedVectors ρ U) := Module.nontrivial_of_finrank_eq_succ dρ
  have : Nontrivial (fixedVectors τ U) := Module.nontrivial_of_finrank_eq_succ dτ
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors ρ U)
  obtain ⟨y, hy⟩ := exists_ne (0 : fixedVectors τ U)
  refine nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK hρ.1 hi hτ.1 hj x y
    (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h)) ?_
  intro f
  rw [cornerAction_eq_distribution_smul μ ρ hρ K hK dρ,
    cornerAction_eq_distribution_smul μ τ hτ K hK dτ]
  change kpSphericalCornerCharacter μ ρ hρ K hK dρ f • x = 0 ↔
    kpSphericalCornerCharacter μ τ hτ K hK dτ f • y = 0
  rw [heq, smul_eq_zero, smul_eq_zero]
  simp only [hx, hy]

end Langlands.KazhdanPatterson
