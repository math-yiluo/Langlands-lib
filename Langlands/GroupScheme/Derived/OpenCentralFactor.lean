import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.SubgroupFunctor.FppfProductSolvable
import Langlands.GroupScheme.CentralIsogeny.CommutatorDescent
import Langlands.GroupScheme.Derived.SemisimplePerfectProof
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.FiniteTypeMonomorphismProof
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.SimplyConnected.DerivedCover

/-! # Derived covers from an open subgroup of a central factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

universe u

variable {F : Type u} [Field F] {K A M E D C : GroupScheme (Spec (CommRingCat.of F))}

/-- A closed subgroup of `A` whose image in `K` generates the image of `A`
fppf locally together with central elements. -/
structure CentralFactor (a : A ⟶ K) (m : M ⟶ K) where
  inclusion : M ⟶ A
  comp : inclusion ≫ a = m
  closed : IsClosedSubgroup inclusion
  closedA : IsClosedSubgroup a
  localProduct : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ A.X),
    SubgroupFunctor.FppfLocallyInProduct (center K) (SubgroupFunctor.range m) (x ≫ a.hom.hom)

namespace CentralFactor

variable {a : A ⟶ K} {m : M ⟶ K} (P : CentralFactor a m)

/-- Build the inclusion of the factor from the containment of its image. -/
def ofLocalProduct (ha : IsClosedSubgroup a) (hm : IsClosedSubgroup m)
    (hle : SubgroupFunctor.range m ≤ SubgroupFunctor.range a)
    (hl : ∀ (U : Over (Spec (CommRingCat.of F))) (y : U ⟶ K.X),
      y ∈ (SubgroupFunctor.range a).carrier U →
      ∃ (V : Over (Spec (CommRingCat.of F))) (p : V ⟶ U),
        Flat p.left ∧ Surjective p.left ∧ LocallyOfFinitePresentation p.left ∧
        ∃ (w : V ⟶ K.X) (g : V ⟶ M.X),
          w ∈ (center K).carrier V ∧ p ≫ y = w * (g ≫ m.hom.hom)) : CentralFactor a m := by
  have : Mono a.hom.hom := ha.mono_overHom
  have : Mono m.hom.hom := hm.mono_overHom
  have he := SubgroupFunctor.factorOfRangeLE_comp hle
  refine ⟨SubgroupFunctor.factorOfRangeLE hle, he, ha.of_comp (by rw [he]; exact hm), ha, ?_⟩
  intro U x
  obtain ⟨V, p, hf, hs, hp, w, g, hw, hx⟩ := hl U _ ⟨x, rfl⟩
  exact ⟨V, p, hf, hs, hp, w, g ≫ m.hom.hom, hw, ⟨g, rfl⟩, hx⟩

theorem containsCommutators : (SubgroupFunctor.range P.inclusion).ContainsCommutators := by
  intro U x y
  obtain ⟨V, v, hf, hs, hl, z, b, w, c, hz, hb, hw, hc, hx, hy⟩ :=
    (P.localProduct U x).exists_common (P.localProduct U y)
  have : Mono P.inclusion.hom.hom := P.closed.mono_overHom
  have : Mono a.hom.hom := P.closedA.mono_overHom
  apply SubgroupFunctor.isFppfLocal_range _ _ _ v hf hs hl
  have hm : (v ≫ (x * y * x⁻¹ * y⁻¹)) ≫ a.hom.hom ∈ (SubgroupFunctor.range m).carrier V := by
    simp only [Category.assoc, MonObj.mul_comp, GrpObj.inv_comp, MonObj.comp_mul,
      GrpObj.comp_inv, hx, hy]
    rw [(commute_of_mem_center hz b).eq, (commute_of_mem_center hw c).eq,
      commutator_mul_central b c z w (commute_of_mem_center hz) (commute_of_mem_center hw)]
    exact mul_mem (mul_mem (mul_mem hb hc) (inv_mem hb)) (inv_mem hc)
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hm
  refine SubgroupFunctor.mem_range.mpr ⟨t, (cancel_mono a.hom.hom).mp ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, P.comp]
  exact ht

private theorem closed_open (hA : IsConnectedReductive A)
    {j : M ⟶ A} (hj : IsClosedSubgroup j) (hE : IsConnectedReductive E)
    (e : E ⟶ M) [IsOpenImmersion e.hom.hom.left] : IsClosedSubgroup e := by
  have : IsAffineHom A.X.hom := hA.isAffineHom
  have : Smooth A.X.hom := hA.smooth
  have : IsClosedImmersion j.hom.hom.left := hj
  have : LocallyOfFiniteType M.X.hom := by rw [← Over.w j.hom.hom]; infer_instance
  have : IsAffineHom M.X.hom := by rw [← Over.w j.hom.hom]; infer_instance
  have : IsAffineHom E.X.hom := hE.isAffineHom
  have : Smooth E.X.hom := hE.smooth
  exact finiteTypeMonomorphism F E M e

private theorem factor_open {W : GroupScheme (Spec (CommRingCat.of F))}
    (hW : IsConnectedReductive W) (f : W ⟶ M) (e : E ⟶ M)
    [IsOpenImmersion e.hom.hom.left] (he : IsClosedSubgroup e) : ∃ g : W ⟶ E, g ≫ e = f := by
  have : IsClosedImmersion e.hom.hom.left := he
  have : ConnectedSpace W.X.left := hW.connectedSpace
  have hcl : IsClopen (Set.range e.hom.hom.left) :=
    ⟨e.hom.hom.left.isClosedEmbedding.isClosed_range, e.hom.hom.left.isOpenEmbedding.isOpen_range⟩
  have hpre := hcl.preimage f.hom.hom.left.continuous
  have hne : (f.hom.hom.left ⁻¹' Set.range e.hom.hom.left).Nonempty := by
    let t := IdentityComponent.basePoint F
    refine ⟨η[W.X].left t, η[E.X].left t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← Over.comp_left, ← Over.comp_left,
      IsMonHom.one_hom, IsMonHom.one_hom]
  have hsub : Set.range f.hom.hom.left ⊆ Set.range e.hom.hom.left := by
    rintro _ ⟨t, rfl⟩
    exact (show t ∈ f.hom.hom.left ⁻¹' Set.range e.hom.hom.left by rw [hpre.eq_univ hne]; trivial)
  exact ⟨IdentityComponent.liftHom e f hsub, IdentityComponent.liftHom_fac e f hsub⟩

/-- The derived group of a connected reductive open subgroup of the factor
maps isomorphically onto the derived group of `A`. -/
theorem isDerivedSubgroup (hA : IsConnectedReductive A)
    {e : E ⟶ M} (he : IsOpenImmersion e.hom.hom.left) (hE : IsConnectedReductive E)
    {d : D ⟶ E} (hd : IsDerivedSubgroup d) : IsDerivedSubgroup (d ≫ e ≫ P.inclusion) := by
  have hc := closed_open hA P.closed hE e
  refine ⟨hd.1.comp (hc.comp P.closed), le_antisymm ?_ ?_⟩
  · intro U x hx
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Grp.comp_hom_hom, ← Category.assoc]
    apply mem_derivedSubgroup_comp
    rw [← hd.2]
    exact ⟨t, rfl⟩
  obtain ⟨_, W, _, w, _, _, _, _, _, hw, _⟩ := reductiveCentralDerivedProduct F A hA
  have hW := derivedSubgroupSemisimple F A W w hA hw
  have hle : SubgroupFunctor.range w ≤ SubgroupFunctor.range P.inclusion :=
    hw.range_le _ P.closed P.containsCommutators
  have : Mono w.hom.hom := hw.1.mono_overHom
  have : Mono P.inclusion.hom.hom := P.closed.mono_overHom
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_range_le hle
  obtain ⟨g, hg⟩ := factor_open hW.isConnectedReductive f e hc
  have hge : SubgroupFunctor.range g ≤ SubgroupFunctor.range d := by
    rw [hd.2]
    intro U x hx
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply mem_derivedSubgroup_comp
    rw [semisimplePerfect F W hW]
    exact Subgroup.mem_top _
  have : Mono d.hom.hom := hd.1.mono_overHom
  have : Mono g.hom.hom := by
    have h : g.hom.hom ≫ (e ≫ P.inclusion).hom.hom = w.hom.hom := by
      rw [← Grp.comp_hom_hom, ← Category.assoc, hg, hf]
    exact mono_of_mono_fac h
  obtain ⟨l, hl⟩ := SubgroupFunctor.exists_factor_of_range_le hge
  rw [← hw.2]
  exact SubgroupFunctor.range_le_of_factor l
    (by rw [← Category.assoc, hl, ← Category.assoc, hg, hf])

theorem derivedCover (hA : IsConnectedReductive A)
    {e : E ⟶ M} (he : IsOpenImmersion e.hom.hom.left)
    {d : D ⟶ E} {π : C ⟶ D} (hπ : IsSimplyConnectedDerivedCover d π) :
    IsSimplyConnectedDerivedCover (d ≫ e ≫ P.inclusion) π :=
  ⟨hA, P.isDerivedSubgroup hA he hπ.isConnectedReductive hπ.isDerivedSubgroup,
    hπ.isSimplyConnectedCover⟩

end CentralFactor
end Langlands.GroupScheme
