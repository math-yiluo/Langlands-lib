import Langlands.Representation.RealReductive.CuspidalStagesPairModule
import Langlands.Representation.RealReductive.VoganBiproduct
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness
import Langlands.Representation.RealReductive.HarishChandraTranslationHilbertModel
import Langlands.Representation.RealReductive.CayleyOnePairSum

/-! # Translating the exact sequence of a two-term Hilbert sum -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w i j k s r l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace GKModule

/-- Existence of a short exact sequence `0 → X → Y → Z → 0`, allowing the
three carriers to live in different universes. -/
def HasShortExactSequence (X : GKModule.{u,v,i} R) (Y : GKModule.{u,v,j} R)
    (Z : GKModule.{u,v,k} R) : Prop :=
  ∃ (f : X.Space →ₗ[ℂ] Y.Space) (g : Y.Space →ₗ[ℂ] Z.Space),
    X.IsIntertwiner Y f ∧ Y.IsIntertwiner Z g ∧ Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f = LinearMap.ker g

private theorem comp_joint {X : GKModule.{u,v,i} R} {Y : GKModule.{u,v,j} R}
    {Z : GKModule.{u,v,k} R} {a : X.Space →ₗ[ℂ] Y.Space} {b : Y.Space →ₗ[ℂ] Z.Space}
    (hb : Y.IsIntertwiner Z b) (ha : X.IsIntertwiner Y a) : X.IsIntertwiner Z (b.comp a) :=
  ⟨fun k x => (congrArg b (ha.1 k x)).trans (hb.1 k _),
    fun W x => (congrArg b (ha.2 W x)).trans (hb.2 W _)⟩

theorem HasShortExactSequence.of_equivalent {X : GKModule.{u,v,i} R} {Y : GKModule.{u,v,j} R}
    {Z : GKModule.{u,v,k} R} {X' : GKModule.{u,v,s} R} {Y' : GKModule.{u,v,r} R}
    {Z' : GKModule.{u,v,l} R} (h : HasShortExactSequence X Y Z)
    (hX : X.IsEquivalent X') (hY : Y.IsEquivalent Y') (hZ : Z.IsEquivalent Z') :
    HasShortExactSequence X' Y' Z' := by
  obtain ⟨f, g, hf, hg, hi, hs, he⟩ := h
  obtain ⟨a, ha⟩ := hX.symm
  obtain ⟨b, hb⟩ := hY
  obtain ⟨c, hc⟩ := hZ
  have hb' : Y'.IsIntertwiner Y b.symm.toLinearMap := by
    refine ⟨fun k y => b.injective ?_, fun W y => b.injective ?_⟩
    · exact (b.apply_symm_apply _).trans ((hb.1 k _).trans
        (congrArg (Y'.compactAction k) (b.apply_symm_apply y))).symm
    · exact (b.apply_symm_apply _).trans ((hb.2 W _).trans
        (congrArg (Y'.lieAction W) (b.apply_symm_apply y))).symm
  refine ⟨b.toLinearMap.comp (f.comp a.toLinearMap), c.toLinearMap.comp (g.comp b.symm.toLinearMap),
    comp_joint hb (comp_joint hf ha), comp_joint hc (comp_joint hg hb'),
    b.injective.comp (hi.comp a.injective), c.surjective.comp (hs.comp b.symm.surjective), ?_⟩
  ext y
  rw [LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_eq_top.mpr a.surjective,
    Submodule.map_top, he, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change c (g (b.symm (b x))) = 0
    rw [b.symm_apply_apply, LinearMap.mem_ker.mp hx, map_zero]
  · intro hy
    exact ⟨b.symm y, LinearMap.mem_ker.mpr (c.injective (hy.trans (map_zero c).symm)),
      b.apply_symm_apply y⟩

/-- A finite-dimensional translation takes an admissible exact sequence to
an exact sequence in its specified generalized central block. -/
theorem HasShortExactSequence.translation {X Y Z : GKModule.{u,v,w} R}
    (h : HasShortExactSequence X Y Z) (F : GKModule.{u,v,i} R) [FiniteDimensional ℂ F.Space]
    (χ : R.envelopingCenter → ℂ) (hI : R.IsInnerType) (hX : X.IsAdmissible)
    (hY : Y.IsAdmissible) (hZ : Z.IsAdmissible) :
    HasShortExactSequence (X.translation F χ hI) (Y.translation F χ hI) (Z.translation F χ hI) := by
  obtain ⟨f, g, hfg⟩ := h
  exact ⟨_, _, isShortExact_translation F χ hI hX hY hZ (f := f) (g := g) hfg⟩

end GKModule

/-- Extract the inclusion of the first summand and projection onto the second
from a two-term orthogonal decomposition. -/
theorem RealReductiveGroup.IsAdjacentLimitSum.hasShortExactSequence (R : RealReductiveGroup A G)
    {π σ τ : HilbertRepresentation.{v,w} G} (h : RealReductiveGroup.IsAdjacentLimitSum π σ τ) :
    GKModule.HasShortExactSequence (hilbertGKModule R σ) (hilbertGKModule R π)
      (hilbertGKModule R τ) := by
  obtain ⟨j, hj, ho, hs⟩ := h
  let V : Bool → HilbertRepresentation.{v,w} G := fun a => if a then σ else τ
  have hspan : (⨆ a, LinearMap.range (j a).toLinearMap) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨z, rfl⟩ := hs x
    exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a ⟨z a, rfl⟩
  obtain ⟨l, hl, hb⟩ := isPairModuleDirectSum_of_orthogonal R (π := π) (τ := V) j
    (fun a => (hj a).2) ho hspan
  obtain ⟨B⟩ := ModuleRep.Biproduct.of_bijective (X := hilbertPairModule R π)
    (Y := fun a => hilbertPairModule R (V a)) l hl hb
  have hd (a) (x) : B.p a (B.j a x) = x := DFunLike.congr_fun (B.diag a) x
  refine ⟨B.j true, B.p false, B.hj true, B.hp false, (show Function.LeftInverse (B.p true)
    (B.j true) from hd true).injective, fun x => ⟨B.j false x, hd false x⟩, ?_⟩
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun (B.off false true (by decide)) x)
  · intro x hx
    have hz : B.p false x = 0 := LinearMap.mem_ker.mp hx
    have ht := B.total
    rw [Fintype.sum_bool] at ht
    have he : B.j true (B.p true x) + B.j false (B.p false x) = x :=
      LinearMap.congr_fun ht x
    rw [hz, map_zero, add_zero] at he
    exact ⟨B.p true x, he⟩

end Langlands.RealReductive
