import Langlands.Representation.CuspidalInduction.GenericRay
/-! Split a radical intersection into two prescribed parts by means of
complete ordered positive blocks in a generic refinement. The blocks
are taken with their double-root contributions intact. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.GroupScheme.RealTorusSpace
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
    {Z : P.CentralizerFiltration} (A : RootData Z)

def BlocksOrdered (P : ParahoricBuildingData G) : Prop :=
  ∀ (x : P.Apartment) (r : ℝ≥0) (m : cocharacterLattice P.S) {n : ℕ}
    (a : Fin n → characterLattice P.S), Set.range a = RelativeRoot.indivisiblePositiveRoots P.i m →
    Set.range (P.apartment.orderedFiltrationBlockProduct x (fun _ => (r:ℝ)) a) =
      (part P x r m : Set (rationalPoints G))

variable (blocks_order : BlocksOrdered P)
open Langlands.Parahoric
variable {x : P.Apartment} {r : ℝ≥0} {v : TranslationSpace P.i}
    {B C : Subgroup (rationalPoints G)}

def coversRoots (P : ParahoricBuildingData G) (v : TranslationSpace P.i)
    (K B C : Subgroup (rationalPoints G)) : Prop :=
  ∀ a : relativeRoots P.i, 0 < rootForm P.i a v →
    rootGroupPoints P.i a.val ⊓ K ≤ B ∨ rootGroupPoints P.i a.val ⊓ K ≤ C

include A blocks_order

theorem ordered_sector (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i)
    (cover : coversRoots P v (Z.moyPrasad x r) B C) :
    Pair.Factors (positive P.i v ⊓ Z.moyPrasad x r) B C := by
  let U := positive P.i v
  let M := middle P.i v
  let K := Z.moyPrasad x r
  obtain ⟨ν,refines,span⟩ := chamber_cover A x r v
  let T := RelativeRoot.indivisiblePositiveRoots P.i ν
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have finite : T.Finite :=
    (P.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots P.i).subset
      (fun _ ha => ha.1.1)
  let blocks := P.apartment.filtrationBlock x (fun _ => (r:ℝ))
  have fit : ∀ i ∈ T, blocks i ⊆ M ∨ blocks i ⊆ (U ⊓ K) ⊓ B ∨ blocks i ⊆ (U ⊓ K) ⊓ C := by
    intro i hi
    let a : relativeRoots P.i := ⟨i,hi.1.1⟩
    have full := block_full (P := P) x (fun _ => (r:ℝ)) i
    rcases (refines a hi.2).eq_or_lt with eq|gt
    · exact Or.inl fun _ hg => Subgroup.mem_sup_right
        (generator P.i (· = 0) v a eq.symm (full hg))
    have inK : ∀ g ∈ blocks i, g ∈ rootGroupPoints P.i a.val ⊓ K :=
      fun _ hg => ⟨full hg,block_le Z x r a hg⟩
    have inc : ∀ g ∈ blocks i, g ∈ U ⊓ K :=
      fun g hg => ⟨generator P.i (0 < ·) v a gt (full hg),(inK g hg).2⟩
    right
    rcases cover a gt with b|c
    · exact Or.inl fun g hg => ⟨inc g hg,b (inK g hg)⟩
    exact Or.inr fun g hg => ⟨inc g hg,c (inK g hg)⟩
  intro g hg
  have orders : ∀ n, ∀ a : Fin n → characterLattice P.S, Set.range a = T →
      ∃ p : Fin n → rationalPoints G, (∀ j, p j ∈ blocks (a j)) ∧ (List.ofFn p).prod = g := by
    intro n a ha
    have range := blocks_order x r ν a ha
    have go : g ∈ Set.range (P.apartment.orderedFiltrationBlockProduct x (fun _ => (r:ℝ)) a) := by
      rw [range]
      exact span hg
    obtain ⟨p,eq⟩ := go
    exact ⟨fun j => (p j).val,fun j => (p j).property,eq⟩
  obtain ⟨m,hm,b,hb,c,hc,eq⟩ := runs (L := M) (U := (U ⊓ K) ⊓ B) (V := (U ⊓ K) ⊓ C) finite fit orders
  have inner := U.mul_mem hg.1 (U.inv_mem (U.mul_mem hb.1.1 hc.1.1))
  rw [← eq,mul_inv_cancel_right] at inner
  have em : m = 1 := by
    simpa using separate (P := P) v 1 (Subgroup.one_mem _) m hm (by simpa using inner)
  rw [em,one_mul] at eq
  exact ⟨b,hb,c,hc,eq⟩

theorem strict_sector (x : P.Apartment) (r : ℝ≥0) (v : TranslationSpace P.i)
    (cover : coversRoots P v (Z.moyPrasadPlus x r) B C) :
    Pair.Factors (positive P.i v ⊓ Z.moyPrasadPlus x r) B C := by
  intro g hg
  obtain ⟨s,lt,hs⟩ := (RootData.strict_mem Z x r g).mp hg.2
  have sub : Z.moyPrasad x s ≤ Z.moyPrasadPlus x r := le_iSup₂_of_le _ lt le_rfl
  have small : coversRoots P v (Z.moyPrasad x s) B C := by
    intro a ha
    have le := inf_le_inf_left (rootGroupPoints P.i a.val) sub
    exact (cover a ha).imp (le.trans ·) (le.trans ·)
  obtain ⟨b,hb,c,hc,e⟩ := ordered_sector A blocks_order x s v small g ⟨hg.1,hs⟩
  exact ⟨b,⟨⟨hb.1.1,sub hb.1.2⟩,hb.2⟩,c,⟨⟨hc.1.1,sub hc.1.2⟩,hc.2⟩,e⟩

end CuspidalInduction.RootMotion
