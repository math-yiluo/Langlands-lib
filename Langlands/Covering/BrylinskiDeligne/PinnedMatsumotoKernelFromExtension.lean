import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoExtensionStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoKernelStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergPresentationStatement
import Langlands.Covering.BrylinskiDeligne.PinnedHigherRankSteinbergUniversalStatement
import Langlands.Covering.BrylinskiDeligne.PinnedLongSimpleRoots
import Langlands.Covering.BrylinskiDeligne.PinnedMatsumotoKernelReduction

/-!
# Matsumoto's kernel theorem from the existence of extensions

`pinnedHigherRankMatsumotoKernel_of_extension` deduces
`PinnedHigherRankMatsumotoKernelStatement` from the universality of the pinned Steinberg
projection, the Steinberg presentation of the rational points, and the surjective half of
Matsumoto's Theorem 5.10 (`PinnedHigherRankMatsumotoExtensionStatement`).
-/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
open Langlands.KTheory PinnedSteinbergDefect

universe u

private theorem exists_unit_sq_ne_one (k : Type u) [Field k] [Infinite k] :
    ∃ v : kˣ, (v : k) ^ 2 ≠ 1 := by
  classical
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset k)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  obtain ⟨h0, h1, h2⟩ := hx
  refine ⟨Units.mk0 x h0, fun h => ?_⟩
  rw [Units.val_mk0, sq] at h
  rcases mul_self_eq_one_iff.mp h with e | e
  · exact h1 e
  · exact h2 e

/-- Matsumoto's kernel theorem in rank at least two follows from the universality of the
pinned Steinberg projection, the Steinberg presentation, and the realization of every
Steinberg cocycle (bilinear outside symplectic type) by a central extension. -/
theorem pinnedHigherRankMatsumotoKernel_of_extension
    (hU : PinnedHigherRankSteinbergUniversalStatement.{u, u})
    (hP : PinnedHigherRankSteinbergPresentationStatement.{u})
    (hE : PinnedHigherRankMatsumotoExtensionStatement.{u, u}) :
    PinnedHigherRankMatsumotoKernelStatement.{u} := by
  intro k _ G _ p hsc hI hcard hinf D M projection longSimpleRoots symplecticType
  let : p.rootDatum.IsReduced := p.isReduced
  have h : IsUniversalCentralExtension.{u} projection := hU k G p hsc hI hcard (Or.inl hinf) M
  have hPb := hP k G p hsc hI hcard M
  have : Infinite k := hinf
  obtain ⟨v, hv⟩ := exists_unit_sq_ne_one k
  have hne : p.base.support.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨α₀, hα₀⟩ :=
    exists_isLongRoot_simple p M .atLeastTwo h v hv ⟨hne.choose, hne.choose_spec⟩
  let S := chevalleySteinbergData D .atLeastTwo
  let K : Subgroup (SteinbergGroup k S) :=
    Subgroup.closure (Set.range fun ab : kˣ × kˣ =>
      SteinbergGroup.torusDefect S (α₀ : p.rootIndex) ab.1 ab.2)
  have hK : K ≤ projection.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact (defect p M .atLeastTwo α₀ a b).property
  have hgen : projection.ker ≤ K := by
    refine ker_le_of_long_simple p M .atLeastTwo h hPb.1 K hK v hv (fun i hi => ?_)
    refine SplitPinning.long_simple_propagate p hI α₀ i hα₀ hi
      (fun β => DefectsIn p .atLeastTwo K β)
      (fun a b => Subgroup.subset_closure ⟨(a, b), rfl⟩) ?_
    intro i j hj hij
    exact defectsIn_of_unit_pairing p M .atLeastTwo h K hij hj
  have hlong : (α₀ : p.rootIndex) ∈ longSimpleRoots := ⟨α₀.property, hα₀⟩
  obtain ⟨φs, hφs⟩ := exists_rootSymbolHom p M .atLeastTwo h v hv α₀
  have hEx := hE k G p hsc hI hcard hinf M
  refine ⟨fun hsymp => ?_, fun hns => ?_⟩
  · obtain ⟨E, _, incl, q, f, hincl, -, hq, -, hqf, hf⟩ :=
      (hEx (SymplecticSteinbergK2 k)).1 hsymp (SymplecticSteinbergK2.universalCocycle k)
    exact SteinbergGroup.hasMatsumotoKernel_of_realization projection longSimpleRoots
      SymplecticSteinbergK2.symbol (fun f g hfg => SymplecticSteinbergK2.hom_ext hfg)
      h.isCentralExtension.2 α₀ hlong φs (fun a b => congrArg Subtype.val (hφs a b)) hgen
      incl q f hincl hq hqf hf
  · obtain ⟨β, hβ⟩ := SplitPinning.exists_unit_pairing_of_long_simple p hI hcard hns α₀ hα₀
    let : CommGroup projection.ker :=
      { (inferInstance : Group projection.ker) with
        mul_comm := fun x y => Subtype.ext
          (Subgroup.mem_center_iff.mp (h.isCentralExtension.2 y.property) x) }
    have hright : ∀ a b₁ b₂ : kˣ, φs (SymplecticSteinbergK2.symbol a (b₁ * b₂)) =
        φs (SymplecticSteinbergK2.symbol a b₁) * φs (SymplecticSteinbergK2.symbol a b₂) := by
      intro a b₁ b₂
      apply Subtype.ext
      rw [hφs, Subgroup.coe_mul, hφs, hφs]
      exact torusDefect_mul_right p M .atLeastTwo h α₀ β hβ a b₁ b₂
    obtain ⟨φ, hφ⟩ := exists_milnorSymbolHom φs hright
    obtain ⟨E, _, incl, q, f, hincl, -, hq, -, hqf, hf⟩ :=
      (hEx (MilnorK2 k)).2 hns (MilnorK2.symbol k)
    exact SteinbergGroup.hasMatsumotoKernel_of_realization projection longSimpleRoots
      (MilnorK2.symbol k) (fun f g hfg => MilnorK2.hom_ext hfg)
      h.isCentralExtension.2 α₀ hlong φ
      (fun a b => by rw [hφ, hφs]; rfl) hgen incl q f hincl hq hqf hf

end Langlands.Covering.BrylinskiDeligne
