import Langlands.Endoscopy.GenericIntertwining.ComplementIntegral
import Langlands.Endoscopy.GenericIntertwining.WeylCosetChart
import Langlands.Representation.Plancherel.DynamicCommonLeviOrderedRadicals
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.BruhatTits.Unipotent.JacquetCompactContainmentProof
import Langlands.BruhatTits.Unipotent.CompactOpenContainmentProof

/-! # Parabolics, lifts and Weyl integral complements on rational points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

universe u

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
local notation "Y" => (CommGroupScheme.toGrp (Gm (Spec (CommRingCat.of k))) ⟶ G)

/-- A dynamic parabolic with the literal Levi and unipotent groups of rational points. -/
def datum (χ : Y) : Parabolic Γ :=
  ⟨parabolic χ, levi χ, radical χ, decomposition χ, radical_isClosed χ⟩

/-- Conjugate a cocharacter by the actual group element. -/
abbrev moved (χ : Y) (g : Γ) : Y := χ ≫ (G.innerIso g).hom

/-- Equality of centralizer subgroup functors suffices to construct a lift. -/
def lift (χ ψ : Y) (g : Γ) (h : Dynamic.centralizer (moved χ g) = Dynamic.centralizer ψ) :
    Lift (datum χ) (datum ψ) where
  rep := g
  carries x := by
    change x ∈ levi χ ↔ _ ∈ (Dynamic.centralizer ψ).carrier (Over.mk (𝟙 _))
    rw [← h]
    simpa only [constantPoint_self] using Dynamic.mem_centralizer_conj χ g (x := x)

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem moved_radical (χ : Y) (g : Γ) :
    movedRadical (radical χ) g = radical (moved χ g) := by
  ext x
  change g⁻¹ * x * (g⁻¹)⁻¹ ∈ radical χ ↔ _
  rw [inv_inv]
  simpa [constantPoint_self, mul_assoc] using Dynamic.mem_unipotent_conj χ g (x := g⁻¹ * x * g)

omit [LocallyOfFiniteType G.X.hom] in
theorem compact_containment (hG : IsConnectedReductive G) (χ : Y) :
    Jacquet.Localization.IsLimitOfCompactSubgroups (datum χ).N :=
  BruhatTits.dynamicUnipotent_isLimitOfCompactSubgroups
    BruhatTits.dynamicUnipotentCompactOpenContainment k G hG χ

variable {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (a : Lift (datum χ) (datum ψ)) (b : Lift (datum ψ) (datum ξ))
    {w : Lift (datum χ) (datum ξ)}

/-- The root subgroup for the integral is the target radical intersected
with the conjugate of the opposite source radical. -/
abbrev complement : Subgroup (datum ψ).N :=
  (oppositeRadical (moved χ a.rep)).subgroupOf (radical ψ)

variable [Smooth G.X.hom]

theorem closedComplement (h : Dynamic.centralizer (moved χ a.rep) = Dynamic.centralizer ψ) :
    ClosedComplement a.kernel (complement a) := by
  let src := moved χ a.rep
  have hk : a.kernel = (radical src).subgroupOf (radical ψ) :=
    congrArg (fun H => H.subgroupOf (radical ψ)) (moved_radical χ a.rep)
  rw [hk]
  let e := commonLeviRadicalChart src ψ h
  refine ⟨(radical_isClosed src).preimage continuous_subtype_val,
    (oppositeRadical_isClosed src).preimage continuous_subtype_val, ?_, ?_⟩
  · apply Subgroup.disjoint_def.mpr
    intro x hx hx'
    let y : (radical ψ ⊓ oppositeRadical src : Subgroup Γ) := ⟨x, x.property, hx'⟩
    have he : e (⟨x, hx⟩, 1) = e (1, y) := by
      apply Subtype.ext
      change (x : Γ) * 1 = 1 * (x : Γ)
      rw [mul_one, one_mul]
    exact congrArg (fun p => p.1.val) (e.injective he)
  · intro x
    obtain ⟨⟨s, t⟩, rfl⟩ := e.surjective x
    exact ⟨s.val, s.property, ⟨t.val, t.property.1⟩, t.property.2, rfl⟩

private theorem kernel_le_aux {A : Type u} [Group A] [TopologicalSpace A]
    {D E F : Parabolic A} {f : Lift D E} {g : Lift E F} {l : Lift D F}
    (p : LiftProduct f g l)
    (hd : movedRadical D.N f.rep ⊓ movedRadical F.N g.rep⁻¹ ≤ E.N) :
    l.kernel ≤ g.kernel := by
  intro n hn
  let x := g.rep⁻¹ * (n : A) * g.rep
  have he : g.rep * x * g.rep⁻¹ = (n : A) := by dsimp [x]; group
  have hx : x ∈ movedRadical (D.N) f.rep :=
    (p.mem_moved x).mpr (by rw [he]; exact hn)
  have hy : x ∈ movedRadical F.N g.rep⁻¹ := by
    change (g.rep⁻¹)⁻¹ * x * ((g.rep⁻¹)⁻¹)⁻¹ ∈ F.N
    rw [inv_inv, he]
    exact n.property
  change g.rep⁻¹ * (n : A) * (g.rep⁻¹)⁻¹ ∈ E.N
  rw [inv_inv]
  exact hd (show x ∈ movedRadical D.N f.rep ⊓ movedRadical F.N g.rep⁻¹ from ⟨hx, hy⟩)

omit [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem kernel_le (p : LiftProduct a b w)
    (hd : IsDistanceAdditive (moved χ a.rep) ψ (moved ξ b.rep⁻¹)) :
    w.kernel ≤ b.kernel := by
  apply kernel_le_aux p
  change movedRadical (radical χ) a.rep ⊓ movedRadical (radical ξ) b.rep⁻¹ ≤ radical ψ
  rw [moved_radical, moved_radical]
  exact hd.1

theorem complement_le_overlap
    (ha : Dynamic.centralizer (moved χ a.rep) = Dynamic.centralizer ψ)
    (hb : Dynamic.centralizer (moved ξ b.rep⁻¹) = Dynamic.centralizer ψ)
    (hd : IsDistanceAdditive (moved χ a.rep) ψ (moved ξ b.rep⁻¹)) :
    complement a ≤ b.overlap := by
  intro x hx
  have ht := firstComplement_le_target _ _ _ ha.symm (hb.trans ha.symm) hd
    (show (x : Γ) ∈ radical ψ ⊓ oppositeRadical (moved χ a.rep) from ⟨x.property, hx⟩)
  rw [← moved_radical] at ht
  change (b.rep⁻¹)⁻¹ * (x : Γ) * ((b.rep⁻¹)⁻¹)⁻¹ ∈ radical ξ at ht
  rw [inv_inv] at ht
  exact ht

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
