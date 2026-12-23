import Langlands.Representation.RealReductive.VoganPolarizationLine
import Langlands.Representation.RealReductive.VoganRankOneChange

/-! # The root string on a wall of the polarization gallery -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData
open Langlands.Archimedean HarishChandraPair RealReductiveGroup Module
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)
local notation "C" => γ.cartan
local notation "L" => R.complexLieAlgebra
local notation "W" => Module.Dual ℂ γ.cartan.complexLie

/-- The data of one crossing, with a normalized coroot and opposite root vectors. -/
structure WallString (S : Set W) (α : W) where
  chamber : γ.rootArrangement.Chamber S
  pos : α ∈ S
  wall : RootArrangement.Wall S α
  theta : -(C).thetaWeight α ∈ S \ {α}
  X : (C).compactLie
  regular : α ((C).compactVector X) ≠ 0
  H : (C).complexLie
  E : L
  F : L
  e_mem : E ∈ (C).rootSpace α
  f_mem : F ∈ (C).rootSpace (-α)
  bracket : H.val = ⁅E,F⁆
  two : α H = 2
  negative : (γ.weight H).re < 0

variable {S : Set (Module.Dual ℂ γ.cartan.complexLie)} {α : Module.Dual ℂ γ.cartan.complexLie}

theorem exists_wallString (P : ParabolicPair R) (hp : P.splitPart = (C).ambientSplitLie)
    {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (hn : ∀ β ∈ P.positiveRoots, ∀ Y, P.IsTraceDual β Y → (ν Y).re ≤ 0)
    (h : γ.rootArrangement.Chamber S) (hu : γ.splitFirst P hp ∩ γ.compactFirst P hp ⊆ S)
    (hs : α ∈ γ.splitFirst P hp) (ht : α ∉ γ.compactFirst P hp)
    (ha : α ∈ S) (hw : RootArrangement.Wall S α) : Nonempty (γ.WallString S α) := by
  obtain ⟨H,hH,_⟩ := hs.1.existsUnique_coroot
  obtain ⟨E,he,F,hf,hb⟩ := hH.2
  refine ⟨⟨h,ha,hw,γ.neg_theta_mem_shared P hp hs ht hu,(C).compactDual γ.weight,?_,
    H,E,F,he,hf,hb,hH.1,γ.disputed_coroot_negative P hp hv hn hs ht hH⟩⟩
  have hg : -(α ((C).compactVector ((C).compactDual γ.weight))).im < 0 :=
    (γ.disputed_signs P hp hs ht).2
  intro hz
  rw [hz,Complex.zero_im,neg_zero] at hg
  exact lt_irrefl _ hg

theorem polarizationLine_zero (h : γ.rootArrangement.Chamber S) (d : γ.HasPolarizationDifferential S)
    (x : (γ.chamberCut h).lie) (hx : x.val ∈ (C).rootSum S) :
    (γ.polarizationLine.{u,v,w} h d).lieAction x = 0 := by
  change γ.polarizationWeight S (γ.cartanPart h x) • (1 : Module.End ℂ (ULift.{w} ℂ)) = 0
  rw [γ.cartanPart_zero h x hx,map_zero,zero_smul]

theorem polarizationLine_cartan (h : γ.rootArrangement.Chamber S) (d : γ.HasPolarizationDifferential S)
    (H : (C).complexLie) (x : (γ.polarizationLine.{u,v,w} h d).Space) :
    (γ.polarizationLine.{u,v,w} h d).lieAction ((γ.chamberCut h).cartan H) x = γ.polarizationWeight S H • x := by
  change γ.polarizationWeight S (γ.cartanPart h ((γ.chamberCut h).cartan H)) • x = _
  rw [γ.cartanPart_cartan]

namespace WallString
variable {γ} (s : γ.WallString S α)
local notation "T" => RootArrangement.cross S α

include s in
theorem root : (C).IsRoot α := s.chamber.subset s.pos

theorem coroot : (C).IsCoroot α s.H := ⟨s.two,s.E,s.e_mem,s.F,s.f_mem,s.bracket⟩

include s in
theorem nextChamber : γ.rootArrangement.Chamber (T) := s.chamber.cross s.pos s.wall

theorem e_ne : s.E ≠ 0 := by
  intro he
  have hz : s.H = 0 := Subtype.ext (s.bracket.trans (by rw [he,zero_lie]; rfl))
  exact two_ne_zero (s.two.symm.trans (by rw [hz,map_zero]))

theorem f_ne : s.F ≠ 0 := by
  intro hf
  have hz : s.H = 0 := Subtype.ext (s.bracket.trans (by rw [hf,lie_zero (M := L) s.E]; rfl))
  exact two_ne_zero (s.two.symm.trans (by rw [hz,map_zero]))

theorem neg_regular : (-α) ((C).compactVector s.X) ≠ 0 := neg_ne_zero.mpr s.regular

theorem new_negative : (γ.polarizationWeight (T) s.H).re < 0 := by
  rw [polarizationWeight,LinearMap.add_apply,
    (γ.positiveRho_wall s.chamber s.pos s.wall s.coroot).2,Complex.add_re,Complex.neg_re,Complex.one_re]
  exact add_neg s.negative neg_one_lt_zero

local notation "B" => γ.chamberCut s.chamber
local notation "B'" => γ.chamberCut s.nextChamber
local notation "M" => γ.wallCut s.chamber s.pos s.wall
local notation "I" => insert (-α) (insert 0 S)

include s in
theorem new_eq : (I) = insert α (insert 0 (T)) := by
  have ha := s.pos
  ext x
  simp only [RootArrangement.cross,Set.mem_insert_iff,Set.mem_sdiff,Set.mem_singleton_iff]
  grind

include s in
theorem new_subset : insert 0 (T) ⊆ I := s.new_eq.symm ▸ Set.subset_insert _ _

include s in
theorem e_in : α ∈ I := Or.inr (Or.inr s.pos)

/-- Denominator for the hyperplane after crossing. -/
def raising : WeightDenominator (M).pair :=
  ((M).root_denominator s.root s.e_in s.regular s.e_mem s.e_ne).choose

/-- Denominator for the hyperplane before crossing. -/
def lowering : WeightDenominator (M).pair :=
  ((M).root_denominator s.root.neg (show -α ∈ I from Or.inl rfl) s.neg_regular s.f_mem s.f_ne).choose

theorem raising_val : s.raising.Y.val = s.E :=
  ((M).root_denominator s.root s.e_in s.regular s.e_mem s.e_ne).choose_spec.1

theorem lowering_val : s.lowering.Y.val = s.F :=
  ((M).root_denominator s.root.neg (show -α ∈ I from Or.inl rfl) s.neg_regular s.f_mem s.f_ne).choose_spec.1

theorem lowering_char : s.lowering.χ = (C).inverseRoot (-α) :=
  ((M).root_denominator s.root.neg (show -α ∈ I from Or.inl rfl) s.neg_regular s.f_mem s.f_ne).choose_spec.2

local notation "i" => VoganCartan.Cut.inclusion (B') (M) s.new_subset
local notation "j" => VoganCartan.Cut.inclusion (B) (M) (Set.subset_insert _ _)

theorem new_hyperplane : Hyperplane (i) s.raising := by
  apply (B').hyperplane (M) s.root _ s.new_eq
  · rw [s.raising_val]; exact s.e_mem
  · rw [s.raising_val]; exact s.e_ne
  rintro (hz|ha)
  · exact s.root.1 hz
  have hb : -α ∈ T := Or.inl rfl
  exact (s.nextChamber.neg_mem s.root).mp hb ha

theorem old_hyperplane : Hyperplane (j) s.lowering := by
  apply (B).hyperplane (M) s.root.neg _ rfl
  · rw [s.lowering_val]; exact s.f_mem
  · rw [s.lowering_val]; exact s.f_ne
  rintro (hz|ha)
  · exact s.root.neg.1 hz
  exact (s.chamber.neg_mem s.root).mp ha s.pos

def lowerVector : (B').lie := ⟨s.F,(C).rootSpace_le_sum (Or.inr (Or.inl rfl)) s.f_mem⟩

theorem lowerVector_val : ((i).lieHom s.lowerVector).val = s.F :=
  (B').val_inclusion (M) s.new_subset s.lowerVector

theorem cartan_val (H : (C).complexLie) : ((i).lieHom ((B').cartan H)).val = H.val :=
  (B').val_inclusion (M) s.new_subset ((B').cartan H)

theorem bracket_raising (H : (C).complexLie) :
    ⁅s.raising.Y,(i).lieHom ((B').cartan H)⁆ = -α H • s.raising.Y := by
  apply Subtype.ext
  change ⁅s.raising.Y.val,((i).lieHom ((B').cartan H)).val⁆ = -α H • s.raising.Y.val
  rw [s.raising_val,s.cartan_val,← lie_skew s.E H.val,s.e_mem H,neg_smul]

theorem bracket_lower (H : (C).complexLie) :
    ⁅(i).lieHom s.lowerVector,(i).lieHom ((B').cartan H)⁆ = α H • (i).lieHom s.lowerVector := by
  apply Subtype.ext
  change ⁅((i).lieHom s.lowerVector).val,((i).lieHom ((B').cartan H)).val⁆ =
    α H • ((i).lieHom s.lowerVector).val
  rw [s.lowerVector_val,s.cartan_val,← lie_skew s.F H.val,s.f_mem H,LinearMap.neg_apply,neg_smul,neg_neg]

/-- The opposite root operator and coefficient weight for the new chamber. -/
def string (d : γ.HasPolarizationDifferential (T)) :
    Hyperplane.RootString (i) s.raising (γ.polarizationLine.{u,v,w} s.nextChamber d) where
  x := s.lowerVector
  H := (B').cartan s.H
  μ := γ.polarizationWeight (T) s.H
  neg := s.new_negative
  comm := by
    apply Subtype.ext
    change ⁅s.raising.Y.val,((i).lieHom s.lowerVector).val⁆ = ((i).lieHom ((B').cartan s.H)).val
    rw [s.raising_val,s.lowerVector_val,s.cartan_val,s.bracket]
  weight := by rw [s.bracket_raising,s.two]
  kill := γ.polarizationLine_zero s.nextChamber d s.lowerVector
    ((C).rootSpace_le_sum (show -α ∈ T from Or.inl rfl) s.f_mem)
  scalar := γ.polarizationLine_cartan s.nextChamber d s.H

end WallString
end Langlands.RealReductive.VoganCharacterData
