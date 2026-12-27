import Langlands.Endoscopy.Weighted.SimpleRootPair
import Langlands.Endoscopy.Weighted.ToralRootWall
import Langlands.Endoscopy.Weighted.TransverseRationality

/-! # Inertia at a single pair of roots of order one half -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard LocalGalois.Separable IsLocalRing InducedDiagramProof Langlands.Ngo.Nonstandard

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : BasedDatum} {Γ : Type v} [Group Γ] [Finite Γ]
  {π : UnramifiedQuotient F Γ} {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {Z : ToralPoint D (SeparableClosure F)} {i : D.I} {d : ℝ}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "O" => sepClosureIntegers F

namespace ToralPoint.OnePair

variable (ht : OnePair F Z M i d)
    (h : ∀ x, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z x))
    (hr : ∀ a ∈ M, ∀ b ∈ M, D.datum.reflectionPerm a b ∈ M)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)

theorem wall : ToralRootWall (D := subBased M hr) (residuePoint h) ⟨i, ht.mem⟩ := by
  constructor
  · apply (residue_eq_zero_iff_addValuation (integerValues h (D.datum.root i))).mpr
    change 0 < ν (Z (D.datum.root i))
    rw [ht.order, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    exact ht.pos
  · intro j hj
    change D.datum.root j.val = D.datum.root i ∨ D.datum.root j.val = -D.datum.root i
    by_cases he : j.val = i
    · exact Or.inl (congrArg D.datum.root he)
    by_cases hn : j.val = D.datum.reflectionPerm i i
    · exact Or.inr (D.datum.root_eq_neg_iff.mpr hn)
    exact (residuePoint_root_ne_zero h j.val (ht.unit _ j.property he hn) hj).elim

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local instance : CompleteSpace F := LocalGalois.localNormedField_complete F

include ht h hr hw in
/-- Inertia acts on the vector through at most one reflection. -/
theorem inertia_cases {τ : Gal(K/F)} (hτ : τ ∈ separableInertia F)
    {w : D.X ≃ₗ[ℤ] D.X} (hm : w ∈ leviWeyl D M) (hv : ∀ x, Z (w x) = τ (Z x)) :
    w = 1 ∨ w = D.datum.reflection i := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have hp : (p : O) = 0 := by
    apply Subtype.ext
    simp
  have : CharP (ResidueField O) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast (residue O), hp, map_zero])
  let B := subBased M hr
  have hW : IsUnit (Nat.card B.datum.weylGroup : ResidueField O) := by
    rw [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff (ResidueField O) p]
    exact fun hd => hw (hd.trans (subBased_weyl_dvd M hr))
  have hf (x : D.X) : residuePoint h (w x) = residuePoint h x := by
    have he := (mem_separableInertia_iff F τ).mp hτ (integerValues h x)
    have hx : LocalGalois.integerAut F K τ (integerValues h x) =
        integerValues h (w x) := Subtype.ext (hv x).symm
    rw [hx] at he
    exact he
  rw [← leviWeyl_sub M hr M (Set.Subset.refl _)] at hm
  exact (ht.wall h hr).stabilizer hW (S := {j | j.val ∈ M}) ht.mem w hm hf

open private ToralPoint.one_le_of_inertia from Langlands.Endoscopy.Weighted.TransverseOrders

theorem moved (hs : OnePair F Z M i (1/2)) :
    ∃ τ ∈ separableInertia F, τ (Z (D.datum.root i)) ≠ Z (D.datum.root i) := by
  by_contra! hn
  have hpos : 0 < ν (Z (D.datum.root i)) := by rw [hs.order]; norm_num
  have he := ToralPoint.one_le_of_inertia ((mem_inertiaFixedField_iff F _).mpr hn) hpos
  rw [hs.order, ← WithTop.coe_one, WithTop.coe_le_coe] at he
  norm_num at he

include hr hw in
/-- Some inertia element realizes the reflection on all character values. -/
theorem exists_reflection {b : RegularParameter π σ M} (hz : toralOrbit M Z = b.val)
    (hb : b.Integral) (hs : OnePair F Z M i (1/2)) :
    ∃ τ ∈ separableInertia F, ∀ x, Z (D.datum.reflection i x) = τ (Z x) := by
  obtain ⟨τ, hτ, hn⟩ := hs.moved
  obtain ⟨θ, hc⟩ := RegularParameter.exists_correction hz τ
  have hm := hc.weyl
  rw [show π.proj τ = 1 from π.inertia hτ, map_one,
    show (1 : D.datum.Aut).weightEquiv = 1 from
      (RootPairing.Equiv.weightHom D.datum).map_one, inv_one, mul_one] at hm
  rcases hs.inertia_cases ((b.integral_iff hz).mp hb) hr p hw hτ hm hc.values with he | he
  · exact (hn (by rw [← hc.values, he]; rfl)).elim
  · exact ⟨τ, hτ, by rw [← he]; exact hc.values⟩

end ToralPoint.OnePair

namespace ToralChart
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {e : D.X ≃ₗ[ℤ] geometricCharacters T}

/-- Image of inertia on the integral character lattice, in the specified coordinates. -/
def inertiaImage (e : D.X ≃ₗ[ℤ] geometricCharacters T) : Set (D.X →ₗ[ℤ] D.X) :=
  latticeAction e '' (separableInertia F : Set Gal(K/F))

/-- A single pair of order one half gives precisely the order-two action on the chart. -/
theorem inertiaImage_eq (he : ToralChart M σ π.proj Z e)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hw : ¬ p ∣ Nat.card D.datum.weylGroup)
    (hr : ∀ a ∈ M, ∀ b ∈ M, D.datum.reflectionPerm a b ∈ M)
    (h : ∀ x, 0 ≤ ν (Z x)) (hs : ToralPoint.OnePair F Z M i (1/2)) :
    inertiaImage (D := D) e = {LinearMap.id, (D.datum.reflection i).toLinearMap} := by
  have hcases (τ : Gal(K/F)) (hτ : τ ∈ separableInertia F) :
      latticeAction e τ = LinearMap.id ∨ latticeAction e τ = (D.datum.reflection i).toLinearMap := by
    obtain ⟨⟨w, hm, hw'⟩, hv⟩ := he τ
    rw [show π.proj τ = 1 from π.inertia hτ, map_one,
      show (1 : D.datum.Aut).weightEquiv = 1 from
        (RootPairing.Equiv.weightHom D.datum).map_one, mul_one] at hw'
    rw [hw'] at hv ⊢
    rcases hs.inertia_cases h hr p hw hτ hm hv with h1 | h1
    · exact Or.inl (by rw [h1]; rfl)
    · exact Or.inr (by rw [h1])
  ext f
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact hcases τ hτ
  · rintro (rfl | h')
    · refine ⟨1, (separableInertia F).one_mem, ?_⟩
      ext x
      simp [latticeAction]
    · obtain ⟨τ, hτ, hn⟩ := hs.moved
      refine ⟨τ, hτ, ?_⟩
      rcases hcases τ hτ with heq | heq
      · exact (hn (by rw [← (he τ).2, heq]; rfl)).elim
      · exact heq.trans h'.symm

end ToralChart
end Langlands.Endoscopy.Weighted
