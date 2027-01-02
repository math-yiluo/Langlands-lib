import Langlands.Representation.CuspidalInduction.LocalCenter.System
import Langlands.Representation.CuspidalInduction.LocalCenter.Transport
import Langlands.Representation.CuspidalInduction.Blocks
import Langlands.Representation.CuspidalInduction.IsotypicAverage
import Mathlib.RingTheory.SimpleModule.Rank

/-! The selection of the trivial class. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact
open scoped NNReal
universe uk u v
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {K : Type u} [Group K] [TopologicalSpace K] {M N : S κ K}

abbrev unitObject (κ : Type uk) [Field κ] (K : Type u) [Group K] [TopologicalSpace K] : S κ K :=
  SmoothRep.of (Representation.trivial κ K (ULift.{u} κ)) (fun _ => ⟨⊤,fun _ => rfl⟩)

theorem unit_simple : (unitObject κ K).IsIrreducible := by
  have : IsSimpleModule κ (ULift.{u} κ) := isSimpleModule_iff_finrank_eq_one.mpr
    ((ULift.moduleEquiv : ULift.{u} κ ≃ₗ[κ] κ).finrank_eq.trans (Module.finrank_self κ))
  refine { exists_pair_ne := ⟨⊥,⊤,fun h => bot_ne_top
              (congrArg _root_.Subrepresentation.toSubmodule h)⟩
           eq_bot_or_eq_top := fun S => ?_ }
  rcases eq_bot_or_eq_top S.toSubmodule with h | h
  · exact Or.inl (_root_.Subrepresentation.toSubmodule_injective h)
  · exact Or.inr (_root_.Subrepresentation.toSubmodule_injective h)

theorem unit_appears (c : Blocks.Constant M) (x : M) (nx : x ≠ 0) : Appears (unitObject κ K) M := by
  let f : unitObject κ K ⟶ M := ofHom {
    toLinearMap := (LinearMap.toSpanSingleton κ M x).comp
      (ULift.moduleEquiv : ULift.{u} κ ≃ₗ[κ] κ).toLinearMap
    isIntertwining' k := LinearMap.ext fun a => (c k _).symm }
  refine ⟨f,ULift.up (1 : κ),?_⟩
  change (1 : κ) • x ≠ 0
  rwa [one_smul]

def Sel.trivialClass (κ : Type uk) [Field κ] (K : Type u) [Group K] [TopologicalSpace K] :
    Sel κ K where
  keep N := N.IsIrreducible ∧ Blocks.Constant N
  simple h := h.1
  iso := by
    rintro M N a ⟨i,c⟩
    refine ⟨isIrreducible_of_iso a i,fun g y => ?_⟩
    obtain ⟨x,rfl⟩ := (equivOfIso a).toLinearEquiv.surjective y
    change N.representation g (hom a.hom x) = hom a.hom x
    rw [← (hom a.hom).isIntertwining _ _ g x,c]

theorem Sel.finite_trivialClass : (Sel.trivialClass κ K).Finite := by
  refine ⟨{unitObject κ K},Set.finite_singleton _,?_⟩
  rintro M ⟨i,c⟩
  let _ := Blocks.nontrivial i
  obtain ⟨x,nx⟩ := exists_ne (0 : M)
  exact ⟨_,rfl,(unit_appears c x nx).iso unit_simple i⟩

theorem Conj.constant {g : G} {H J : Subgroup G} {c : MovesGroup g H J}
    {M : S κ H} {N : S κ J} {a : M ≃ₗ[κ] N} (t : Conj c M N a) (h : Blocks.Constant M) :
    Blocks.Constant N := by
  intro j y
  obtain ⟨x,rfl⟩ := a.surjective y
  rw [← t.rev j x, h]

variable {T : Type v} [TopologicalSpace T] [MulAction G T]

def System.averaging (D : Geometry G T) (κ : Type uk) [Field κ] (b : ℝ≥0) (l : List ℝ≥0) :
    System D κ b l where
  atPoint _ := Sel.trivialClass κ _
  equiv _ _ := by
    intro M N a t
    exact ⟨fun ⟨i,c⟩ => ⟨t.simple i,t.constant c⟩,fun ⟨j,d⟩ => ⟨t.symm.simple j,t.symm.constant d⟩⟩
  finite _ := Sel.finite_trivialClass
  face := by
    rintro x y h N ⟨i,c⟩
    let _ := Blocks.nontrivial i
    obtain ⟨v,nv⟩ := exists_ne (0 : N)
    exact ⟨i,unitObject κ _,⟨unit_simple,fun _ _ => rfl⟩,
      unit_appears (fun k => c (Subgroup.inclusion (D.nested b l h) k)) v nv⟩

theorem System.support_averaging (D : Geometry G T) (b : ℝ≥0) (l : List ℝ≥0) :
    (averaging D κ b l).support = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨unitObject κ _,unit_simple,fun _ _ => rfl⟩

variable [IsTopologicalGroup G] {V : Type (max u uk)} [AddCommGroup V] [Module κ V]
  {π : Representation κ G V}

theorem Sel.act_trivialClass (A : CompactOpenData κ G) [CompactSpace A.H] (s : IsSmooth π) :
    (Sel.trivialClass κ A.H).act A.units (Factors.restricted A.H s) = A.avg s := by
  apply Components.ext (Factors.restricted A.H s) A.units
  intro M i f x
  have mem : (show V from hom f x) ∈ copies π M.representation := by
    exact Submodule.mem_iSup_of_mem (ι := M.representation.IntertwiningMap (π.comp A.H.subtype))
      (hom f) ⟨x,rfl⟩
  by_cases c : Blocks.Constant M
  · exact ((Sel.trivialClass κ A.H).act_of_keep A.units ⟨i,c⟩ f x).trans
      (A.onFixed s (A.copies_fixed M.representation c mem)).symm
  exact ((Sel.trivialClass κ A.H).act_of_not_keep A.units i (fun k => c k.2) f x).trans
    (show A.avg s (hom f x) = 0 from A.copies_killed s M.representation i c mem).symm

end CuspidalInduction.LocalCenter
