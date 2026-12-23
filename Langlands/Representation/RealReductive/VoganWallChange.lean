import Langlands.Representation.RealReductive.VoganWallString
import Langlands.Representation.RealReductive.VoganStandardComposite

/-! # Change of the derived inducing line at one wall -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganCharacterData.WallString
open Langlands.Archimedean HarishChandraPair RealReductiveGroup Module
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {γ : VoganCharacterData R} {S : Set (Module.Dual ℂ γ.cartan.complexLie)}
  {α : Module.Dual ℂ γ.cartan.complexLie} (s : γ.WallString S α)
local notation "C" => γ.cartan
local notation "T" => RootArrangement.cross S α
local notation "B" => γ.chamberCut s.chamber
local notation "B'" => γ.chamberCut s.nextChamber
local notation "M" => γ.wallCut s.chamber s.pos s.wall
local notation "i" => VoganCartan.Cut.inclusion (B') (M) s.new_subset
local notation "j" => VoganCartan.Cut.inclusion (B) (M) (Set.subset_insert _ _)

/-- The sum of positive root spaces shared by the two chambers, inside the wall. -/
def common : Submodule ℂ (M).lie := (γ.cartan.rootSum (S \ {α})).comap (M).lie.incl.toLinearMap

theorem common_stable (z : (M).lie) (hz : z ∈ s.common) : ⁅s.raising.Y,z⁆ ∈ s.common :=
  (M).lie_mem_positive s.raising.Y.2 hz

theorem common_trivial (f : γ.HasPolarizationDifferential (T)) (z : (M).lie) (hz : z ∈ s.common) :
    ∃ a, (i).lieHom a = z ∧ (γ.polarizationLine.{u,v,w} s.nextChamber f).lieAction a = 0 := by
  have ha : z.val ∈ (C).rootSum (T) := (C).rootSum_mono (Set.subset_insert _ _) hz
  let a : (B').lie := ⟨z.val,(C).rootSum_mono (Set.subset_insert _ _) ha⟩
  exact ⟨a,Subtype.ext ((B').val_inclusion (M) s.new_subset a),
    γ.polarizationLine_zero s.nextChamber f a ha⟩

theorem old_decomposition (a : (B).lie) :
    ∃ (t : ℂ) (z : (M).lie), z ∈ s.common ∧
      (j).lieHom a = (i).lieHom ((B').cartan (γ.cartanPart s.chamber a)) + t • s.raising.Y + z := by
  let H := γ.cartanPart s.chamber a
  have hm : a.val - H.val ∈ (C).rootSpace α ⊔ (γ.cartan.rootSum (S \ {α})) := by
    have he : insert α (S \ {α}) = S := by
      have hp := s.pos
      ext; simp; grind
    rw [← (C).rootSum_insert,he]
    exact γ.sub_cartanPart_mem s.chamber a
  rw [eq_span_singleton_of_mem_of_finrank_eq_one s.root.finrank_eq_one s.e_mem s.e_ne] at hm
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hm
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hx
  let z : (M).lie := ⟨y,(C).rootSum_mono (M).subset hy⟩
  refine ⟨t,z,hy,Subtype.ext ?_⟩
  change ((j).lieHom a).val = ((i).lieHom ((B').cartan H)).val + t • s.raising.Y.val + y
  rw [(B).val_inclusion,s.cartan_val,s.raising_val]
  exact (sub_eq_iff_eq_add'.mp he.symm).trans (add_assoc _ _ _).symm

theorem group_shift (k : (C).compactSubgroup) :
    s.lowering.χ k * (γ.polarizationCharacter (T) k : ℂ) = (γ.polarizationCharacter S k : ℂ) := by
  rw [s.lowering_char,γ.polarizationCharacter_cross s.chamber s.pos s.theta,mul_left_comm,
    (C).inverseRoot_mul,mul_one]

include s in
theorem weight_shift (H : (C).complexLie) :
    γ.polarizationWeight (T) H + α H = γ.polarizationWeight S H := by
  simp only [polarizationWeight,γ.positiveRho_cross s.chamber s.pos,LinearMap.add_apply,
    LinearMap.sub_apply]
  abel

variable (d : γ.HasPolarizationDifferential S)
  (f : γ.HasPolarizationDifferential (RootArrangement.cross S α))

/-- The two line modules have the same underlying vector space. -/
def coordinates : (γ.polarizationLine.{u,v,w} s.nextChamber f).Space ≃ₗ[ℂ]
    (γ.polarizationLine.{u,v,w} s.chamber d).Space := LinearEquiv.refl ℂ (ULift.{w} ℂ)


private theorem line_group (h : γ.rootArrangement.Chamber S)
    (x : (γ.polarizationLine.{u,v,w} h d).Space) (k : (C).compactSubgroup) :
    (γ.polarizationLine.{u,v,w} h d).groupAction k x = (γ.polarizationCharacter S k : ℂ) • x := rfl

private theorem line_lie (h : γ.rootArrangement.Chamber S)
    (x : (γ.polarizationLine.{u,v,w} h d).Space) (a : (γ.chamberCut h).lie) :
    (γ.polarizationLine.{u,v,w} h d).lieAction a x = γ.polarizationWeight S (γ.cartanPart h a) • x := rfl

set_option maxHeartbeats 800000 in
theorem coordinates_group (k : (C).compactSubgroup) (x : (γ.polarizationLine.{u,v,w} s.nextChamber f).Space) :
    s.coordinates d f (s.lowering.χ k • (γ.polarizationLine.{u,v,w} s.nextChamber f).groupAction k x) =
      (γ.polarizationLine.{u,v,w} s.chamber d).groupAction k (s.coordinates d f x) := by
  rw [line_group,line_group,smul_smul,s.group_shift]
  exact map_smul (s.coordinates d f) _ x

set_option maxHeartbeats 800000 in
theorem coordinates_lie (a : (B).lie) (x : (γ.polarizationLine.{u,v,w} s.nextChamber f).Space) :
    s.coordinates d f ((γ.polarizationLine.{u,v,w} s.nextChamber f).lieAction ((B').cartan (γ.cartanPart s.chamber a)) x +
      α (γ.cartanPart s.chamber a) • x) = (γ.polarizationLine.{u,v,w} s.chamber d).lieAction a (s.coordinates d f x) := by
  rw [γ.polarizationLine_cartan,← add_smul,s.weight_shift (γ.cartanPart s.chamber a),line_lie]
  exact map_smul (s.coordinates d f) _ x

set_option maxHeartbeats 900000 in
/-- The coefficient change between the opposite hyperplanes. -/
def changeLine : (s.string.{u,v,w} f).Change (j) s.lowering (γ.polarizationLine.{u,v,w} s.chamber d) where
  eq := Subtype.ext (s.lowering_val.trans s.lowerVector_val.symm)
  weight := (s.bracket_lower s.H).trans (by rw [s.two]; rfl)
  common := s.common
  stable := s.common_stable
  trivial := s.common_trivial f
  equiv := s.coordinates d f
  group := s.coordinates_group d f
  lie a := by
    obtain ⟨t,z,hz,he⟩ := s.old_decomposition a
    let H := γ.cartanPart s.chamber a
    exact ⟨(B').cartan H,z,t,α H,-α H,hz,he,s.bracket_lower H,s.bracket_raising H,
      s.coordinates_lie d f a⟩

theorem separates : Hyperplane.Separates (γ.polarizationLine.{u,v,w} s.chamber d) (j) s.lowering := by
  apply (B).separates (M) _ _ (α := -α) _ s.neg_regular
    (γ.polarizationLine_cartan s.chamber d ((C).compactVector s.X))
  rw [s.lowering_val]; exact s.f_mem

theorem compact_test : ∃ Y : WeightDenominator (M).pair, Y.Y - s.lowering.Y ∈ s.common ∧
    Y.NilOnTests.{v,u,v,u,w} (M).ambient := by
  have ht : (C).thetaWeight (-α) ∈ S \ {α} := s.theta
  have hn : s.F + R.complexLieCartan s.F ≠ 0 := fun he =>
    (γ.compactRootSum_cross s.chamber s.pos s.theta s.f_mem s.f_ne).2
      (by rw [he]; exact Submodule.zero_mem _)
  obtain ⟨Y,he,hy⟩ := (M).compact_denominator.{u,v,w} s.root.neg (Or.inl rfl)
    ((M).subset ht) s.neg_regular s.f_mem hn
  refine ⟨Y,?_,hy⟩
  change Y.Y.val - s.lowering.Y.val ∈ γ.cartan.rootSum (S \ {α})
  rw [he,s.lowering_val,add_sub_cancel_left]
  exact (C).rootSpace_le_sum ht (VoganCartan.theta_mem_rootSpace s.f_mem)

set_option maxHeartbeats 800000 in
/-- Crossing the wall preserves the derived output and raises the degree by one. -/
theorem derived {n : ℕ} {H : ModuleRep.{v,u,z} R.harishChandraPair}
    (h : IsDerivedRightAdjointValue (B).ambient n
      (γ.polarizationLine.{u,v,max u v w} s.chamber d) H) :
    IsDerivedRightAdjointValue (B').ambient (n+1)
      (γ.polarizationLine.{u,v,max u v w} s.nextChamber f) H := by
  let : CompactSpace (C).compactSubgroup := isCompact_iff_compactSpace.mp (C).isCompact_compactSubgroup
  let : FiniteDimensional ℂ (γ.polarizationLine.{u,v,max u v w} s.chamber d).Space :=
    inferInstanceAs (FiniteDimensional ℂ (ULift.{max u v w} ℂ))
  let : FiniteDimensional ℂ (γ.polarizationLine.{u,v,max u v w} s.nextChamber f).Space :=
    inferInstanceAs (FiniteDimensional ℂ (ULift.{max u v w} ℂ))
  obtain ⟨Y,hy,hn⟩ := s.compact_test.{u,v,max u v w}
  rw [← (B).ambient_comp (M) (Set.subset_insert _ _)] at h
  rw [← (B').ambient_comp (M) s.new_subset]
  obtain ⟨I,J,hi,hj,hc⟩ := h
  have hv : IsDerivedRightAdjointValue ((M).ambient.comp (j)) n
      (γ.polarizationLine.{u,v,max u v w} s.chamber d) (J.cohomologyModule n) :=
    ⟨I,J,hi,hj,J.isCohomology n⟩
  have he := (s.changeLine.{u,v,max u v w} d f).derived s.new_hyperplane s.old_hyperplane
    (M).ambient_geometric (s.separates d) (Y := Y) hy hn hv
  exact he.of_equivalent hc.equivalent

end Langlands.RealReductive.VoganCharacterData.WallString


namespace Langlands.RealReductive.VoganCharacterData
universe u v w z
open Langlands.Archimedean HarishChandraPair Module
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (γ : VoganCharacterData R)

/-- Derived value in the compact degree of a chamber. -/
def IsPolarizationValue (S : Set (Module.Dual ℂ γ.cartan.complexLie))
    (H : ModuleRep.{v,u,z} R.harishChandraPair) : Prop :=
  ∃ (h : γ.rootArrangement.Chamber S) (d : γ.HasPolarizationDifferential S),
    IsDerivedRightAdjointValue (γ.chamberCut h).ambient (finrank ℂ (γ.cartan.compactRootSum S))
      (γ.polarizationLine.{u,v,max u v w} h d) H

/-- Passage from the split-first to the compact-first positive system. -/
theorem derived_gallery (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
    {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (hn : ∀ β ∈ P.positiveRoots, ∀ Y, P.IsTraceDual β Y → (ν Y).re ≤ 0)
    {H : ModuleRep.{v,u,z} R.harishChandraPair}
    (h : γ.IsPolarizationValue.{u,v,w,z} (γ.splitFirst P hp) H) :
    γ.IsPolarizationValue.{u,v,w,z} (γ.compactFirst P hp) H := by
  refine (γ.splitFirst_chamber P hp).gallery (γ.compactFirst_chamber P hp)
    (fun S => γ.IsPolarizationValue.{u,v,w,z} S H) h ?_
  rintro S hs hu _ α ha ht hp' hw ⟨_,d,hv'⟩
  obtain ⟨s⟩ := γ.exists_wallString P hp hv hn hs hu ha ht hp' hw
  let f := γ.differential_cross hs hp' s.theta d
  refine ⟨s.nextChamber,f,?_⟩
  rw [γ.compactRootSum_finrank_cross hs hp' s.theta]
  exact s.derived d f hv'

end Langlands.RealReductive.VoganCharacterData
