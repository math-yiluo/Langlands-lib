import Langlands.Representation.CuspidalInduction.IntegralSigns
import Langlands.Representation.CuspidalInduction.Levels
import Langlands.Representation.CuspidalInduction.Initial
import Langlands.Geometry.Building.KPCentralizerCompatibility

/-! Literal fixed-depth root spans, with a single positive-depth exchange
identity as input. No factorization at weak depth zero is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} (Z : P.CentralizerFiltration)

def part (P : ParahoricBuildingData G) (x : P.Apartment) (r : ℝ≥0) (m : cocharacterLattice P.S) :
    Subgroup (rationalPoints G) := ⨆ a : positiveRelativeRoots P.i m, P.filtration x a.val r

def Exchange : Prop :=
  ∀ (x : P.Apartment) (r : ℝ≥0), 0 < r → ∀ m : cocharacterLattice P.S,
    IsGenericCocharacter P.i m →
    (Z.moyPrasad x r : Set (rationalPoints G)) =
      (part P x r (-m) : Set (rationalPoints G)) * (Z.image r : Set (rationalPoints G)) *
        part P x r m

theorem part_sub (x : P.Apartment) (r : ℝ≥0) (m : cocharacterLattice P.S) :
    part P x r m ≤ Z.moyPrasad x r :=
  iSup_le fun a => Z.filtration_le_moyPrasad x ⟨a.val,a.property.1⟩ r

theorem image_middle (r : ℝ≥0) (v : TranslationSpace P.i) : Z.image r ≤ middle P.i v := by
  rintro _ ⟨z,_,rfl⟩
  exact Subgroup.mem_sup_left (map_mem_centralizerPoints P.centralizer.isRepresentedBy z)

theorem part_along (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i)
    (m : cocharacterLattice P.S)
    (refineSigns : ∀ a : relativeRoots P.i, 0 < latticePairing P.S a.val m →
      0 ≤ rootForm P.i a v) {t : ℝ} (ht : 0 ≤ t) :
    part P x r m ≤ Z.moyPrasad ((t • v) +ᵥ x) r := by
  apply iSup_le
  intro a
  let b : relativeRoots P.i := ⟨a.val,a.property.1⟩
  refine le_trans ?_ (Z.filtration_le_moyPrasad _ b r)
  change P.apartment.filtration x b.val r ≤ P.apartment.filtration _ b.val r
  rw [P.apartment.filtration_vadd _ _ b,map_smul,smul_eq_mul]
  exact P.apartment.filtration_antitone x b.val
    (sub_le_self _ (mul_nonneg ht (refineSigns b a.property.2)))

variable {Z} (ex : Exchange Z)
include ex

theorem Exchange.split (x : P.Apartment) (r : ℝ≥0) (hr : 0 < r)
    (m : cocharacterLattice P.S) (gen : IsGenericCocharacter P.i m)
    (g : rationalPoints G) (hg : g ∈ Z.moyPrasad x r) :
    ∃ a ∈ part P x r m, ∃ b ∈ Z.image r, ∃ c ∈ part P x r (-m), a*b*c = g := by
  have gen' : IsGenericCocharacter P.i (-m) :=
    fun a ha => by rw [map_neg]; exact neg_ne_zero.mpr (gen a ha)
  change g ∈ (Z.moyPrasad x r : Set (rationalPoints G)) at hg
  rw [ex x r hr (-m) gen',neg_neg] at hg
  obtain ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,e⟩ := hg
  exact ⟨a,ha,b,hb,c,hc,e⟩

theorem Exchange.along (y : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let K := Z.moyPrasadPlus y r
    Along (Z.moyPrasadPlus (s • (-v) +ᵥ y) r ⊓ K) K
      (Z.moyPrasadPlus (t • v +ᵥ y) r ⊓ K) := by
  obtain ⟨m,signs⟩ := integral (P := P) v
  obtain ⟨n,gen,pos,neg⟩ := signs.generic
  constructor
  intro g hg
  obtain ⟨u,lt,hu⟩ := (Levels.mem _ (Z.moyPrasad_antitone y) r g).mp hg
  have toK (x : P.Apartment) : Z.moyPrasad x u ≤ Z.moyPrasadPlus x r :=
    le_iSup₂_of_le _ lt le_rfl
  obtain ⟨a,ha,b,hb,c,hc,e⟩ := ex.split y u (zero_le.trans_lt lt) n gen g hu
  have center (x : P.Apartment) : b ∈ Z.moyPrasadPlus x r :=
    toK x (Z.image_le_moyPrasad x u hb)
  refine ⟨a,⟨toK _ (part_along Z y u v n neg ht ha),toK y (part_sub Z _ _ _ ha)⟩,
    b,⟨⟨center _,center y⟩,⟨center _,center y⟩⟩,c,⟨toK _ ?_,toK y (part_sub Z _ _ _ hc)⟩,e⟩
  refine part_along Z y u (-v) (-n) ?_ hs hc
  intro a h
  rw [map_neg,neg_pos] at h
  rw [map_neg,neg_nonneg]
  exact le_of_not_gt fun p => lt_asymm h (pos a p)

end CuspidalInduction.RootMotion
