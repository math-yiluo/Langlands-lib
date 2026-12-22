import Langlands.Endoscopy.SimultaneousTransfer.TowerSeparation
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Rational.ActionLieRigidity
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Torus.SplitReductiveProof

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances
universe u w
variable {F : Type u} [Field F]

namespace LeviCoordinates
variable {G M N : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine N.X.left]

private theorem closed_preimage_fixed {H : GroupScheme (Spec (CommRingCat.of F))}
    (χ : H ⟶ G) (f : G ⟶ G) :
    ((endomorphismFixedSubgroup f).comap χ).IsClosedRepresentable := by
  refine SubgroupFunctor.isClosedRepresentable_of_scheme _
    (equalizer.ι (χ.hom.hom ≫ f.hom.hom) χ.hom.hom) ?_
  intro T x
  rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup, Category.assoc]
  constructor
  · intro h
    exact ⟨equalizer.lift x h, equalizer.lift_ι _ _⟩
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, equalizer.condition, Category.assoc]

/-- Detect fixed cocharacters by their differentials in characteristic zero. -/
theorem fixed_of_tangent [CharZero F] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (f : G ⟶ G) (h : ∀ X : lieKernel (Gm (Spec (CommRingCat.of F))).toGrp F,
      (X.val ≫ χ.hom.hom) ≫ f.hom.hom = X.val ≫ χ.hom.hom) :
    χ ≫ f = χ := by
  let D := (Gm (Spec (CommRingCat.of F))).toGrp
  let : IsAffineHom D.X.hom := isSplitTorus_gm.isAffineHom
  let : Smooth D.X.hom := smooth_gm _
  let : ConnectedSpace D.X.left := isSplitTorus_gm.connectedSpace
  let B := (endomorphismFixedSubgroup f).comap χ
  obtain ⟨H, j, hj, hc⟩ := closed_preimage_fixed χ f
  let : IsClosedImmersion j.hom.hom.left := hc
  have hs : Smooth H.X.hom := affineCartierSmooth F H
    (by rw [← j.hom.hom.w]; infer_instance) (by rw [← j.hom.hom.w]; infer_instance)
  have ht : RelativeRoot.tangentSubmodule B = ⊤ := by
    refine eq_top_iff.mpr fun X _ => ?_
    exact h X.toMul
  have hb : B = ⊤ := RelativeRoot.eq_top_of_smooth_closed_of_tangentSubmodule_eq_top
    j hj hc hs ht
  apply (range_le_endomorphismFixedSubgroup_iff f χ).mp
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  exact SubgroupFunctor.mem_comap.mp (show y ∈ B.carrier T by rw [hb]; trivial)

variable [TopologicalSpace F] {α : G ≅ G} {β : M ≅ M} {δ : N ≅ N}
  (L : LeviCoordinates α β) (W : LeviCoordinates α δ)

/-- Ambient Lie vectors fixed by every twisted adjoint in the chart. -/
def fixedLie : Submodule F (Additive (lieKernel G F)) :=
  ⨅ x, RelativeRoot.tangentSubmodule
    (endomorphismFixedSubgroup (adjointAt α (L.chart.j x)).hom)

theorem mem_fixedLie (X : Additive (lieKernel G F)) :
    X ∈ L.fixedLie ↔ ∀ x,
      X.toMul.val ≫ (adjointAt α (L.chart.j x)).hom.hom.hom = X.toMul.val := by
  rw [fixedLie, Submodule.mem_iInf]
  rfl

theorem mem_chart_of_fixes [CharZero F] (y : rationalPoints G)
    (h : ∀ X ∈ L.fixedLie, X.toMul.val ≫ (adjointAt α y).hom.hom.hom = X.toMul.val) :
    y ∈ Set.range L.chart.j := by
  obtain ⟨χ, hχ⟩ := L.exists_defining
  apply (L.mem_chart_iff hχ y).mpr
  apply fixed_of_tangent
  intro X
  apply h (Additive.ofMul (Lie.targetMap χ F X))
  rw [mem_fixedLie]
  intro x
  have eq := (L.mem_chart_iff hχ _).mp ⟨x, rfl⟩
  change (X.val ≫ χ.hom.hom) ≫ _ = X.val ≫ χ.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, eq]

theorem map_fixedLie_le (g : rationalPoints G) (h : L.mapsInto W g) :
    W.fixedLie.map (Lie.targetEquiv (G.innerIso g) F).toLinearMap ≤ L.fixedLie := by
  rintro _ ⟨X, hX, rfl⟩
  rw [mem_fixedLie]
  intro x
  obtain ⟨y, hy⟩ := h x
  have eq := (W.mem_fixedLie X).mp hX y
  rw [hy] at eq
  change (X.toMul.val ≫ (G.innerIso g).hom.hom.hom) ≫ _ =
    X.toMul.val ≫ (G.innerIso g).hom.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, ← adjointAt_conj, Grp.comp_hom_hom,
    ← Category.assoc, eq]

/-- Dimension of the common fixed subspace, measured over the ground field. -/
def fixedDegree : ℕ := Module.finrank F L.fixedLie

variable [LocallyOfFiniteType G.X.hom]

theorem fixedDegree_le : L.fixedDegree ≤ Module.finrank F (Additive (lieKernel G F)) :=
  L.fixedLie.finrank_le

theorem fixedDegree_antitone (g : rationalPoints G) (h : L.mapsInto W g) :
    W.fixedDegree ≤ L.fixedDegree := by
  have le := Submodule.finrank_mono (L.map_fixedLie_le W g h)
  rwa [LinearEquiv.finrank_map_eq] at le

theorem mapsInto_inv_of_degree_eq [CharZero F] (g : rationalPoints G)
    (h : L.mapsInto W g) (he : W.fixedDegree = L.fixedDegree) : W.mapsInto L g⁻¹ := by
  have eq := Submodule.eq_of_le_of_finrank_eq (L.map_fixedLie_le W g h)
    (by rw [LinearEquiv.finrank_map_eq]; exact he)
  intro y
  apply L.mem_chart_of_fixes
  rw [← eq]
  rintro _ ⟨X, hX, rfl⟩
  have hx := (W.mem_fixedLie X).mp hX y
  change (X.toMul.val ≫ (G.innerIso g).hom.hom.hom) ≫ _ =
    X.toMul.val ≫ (G.innerIso g).hom.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, ← adjointAt_conj, ← TwistedSpace.conj_mul,
    inv_mul_cancel, ParabolicChart.conj_one, Grp.comp_hom_hom, ← Category.assoc, hx]

theorem fixedDegree_lt [CharZero F] (g : rationalPoints G)
    (h : L.mapsInto W g) (hs : ¬ W.mapsInto L g⁻¹) : W.fixedDegree < L.fixedDegree :=
  lt_of_le_of_ne (L.fixedDegree_antitone W g h)
    (fun he => hs (L.mapsInto_inv_of_degree_eq W g h he))

end LeviCoordinates

namespace LocalFamily.LeviTowers
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {Z : LocalFamily.{u,w} F} (A : Z.LeviTowers) (p : Z.Proper)

/-- Give all indices their common fixed Lie dimension in the source. -/
def withDegree : Z.LeviTowers :=
  { A with
    degree := fun p => (Z.sourceLevi p).L.fixedDegree
    bounded := ⟨Module.finrank F (Additive (lieKernel Z.X.G F)) + 1,
      fun p => Nat.lt_succ_of_le (Z.sourceLevi p).L.fixedDegree_le⟩ }

/-- No other representative is conjugate to the given twisted chart. -/
def DistinctAt : Prop :=
  ∀ r ∈ A.reps, ∀ g, (Z.sourceLevi p).L.mapsInto (Z.sourceLevi r).L g →
    (Z.sourceLevi r).L.mapsInto (Z.sourceLevi p).L g⁻¹ → r = p

theorem ordered_withDegree (hd : A.DistinctAt p) : A.withDegree.OrderedAt p := by
  intro r g h
  exact ⟨(Z.sourceLevi p).L.fixedDegree_antitone _ g h,
    fun hr he => hd r hr g h ((Z.sourceLevi p).L.mapsInto_inv_of_degree_eq _ g h he)⟩

theorem separated_withDegree (ss : LeviSemisimpleDescentStatement.{u})
    (complete : A.CompleteAt p) (hd : A.DistinctAt p) : A.withDegree.Separated p :=
  A.withDegree.separated p ss complete (A.ordered_withDegree p hd)

end LocalFamily.LeviTowers
end Langlands.Endoscopy.SimultaneousTransfer
