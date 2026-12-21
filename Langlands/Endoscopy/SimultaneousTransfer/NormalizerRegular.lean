import Langlands.Endoscopy.SimultaneousTransfer.RationalNormalizer
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Mathlib.AlgebraicGeometry.PullbackCarrier

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Transport the same full centralizer model along an intertwiner between
the two algebraic adjoint actions. -/
def RegularModel.transport {θ : G ≅ G} {p q : rationalPoints G} (m : RegularModel θ p)
    (a : G ≅ G) (ha : (adjointAt θ q).hom ≫ a.hom = a.hom ≫ (adjointAt θ p).hom) :
    RegularModel θ q where
  semisimple := by
    let b := GroupScheme.baseChange (toAlgebraicClosure F)
    let c := b.mapIso a
    have s : c.inv ≫ b.map (adjointAt θ q).hom = b.map (adjointAt θ p).hom ≫ c.inv := by
      change b.map a.inv ≫ _ = _ ≫ b.map a.inv
      rw [← Functor.map_comp, ← Functor.map_comp]
      apply congrArg b.map
      rw [Iso.inv_comp_eq, ← Category.assoc, ← ha,
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
    obtain ⟨B, T, i, j, ⟨hi, hj, r, hr⟩, e, d, he, hd⟩ := m.semisimple
    refine ⟨B, T, i ≫ c.inv, j ≫ c.inv,
      ⟨hi.comp_iso c.symm, hj.comp_iso c.symm, r, by rw [← Category.assoc, hr]⟩,
      e, d, ?_, ?_⟩
    · change (i ≫ c.inv) ≫ b.map (adjointAt θ q).hom = _
      change i ≫ b.map (adjointAt θ p).hom = _ at he
      rw [Category.assoc, s, ← Category.assoc, he, Category.assoc]
    · change (j ≫ c.inv) ≫ b.map (adjointAt θ q).hom = _
      change j ≫ b.map (adjointAt θ p).hom = _ at hd
      rw [Category.assoc, s, ← Category.assoc, hd, Category.assoc]
  Z := m.Z
  i := m.i ≫ a.inv
  represents := by
    have h := m.represents.comp_iso a.symm
    have e : SubgroupFunctor.comap a.hom (endomorphismFixedSubgroup (adjointAt θ p).hom) =
        endomorphismFixedSubgroup (adjointAt θ q).hom := by
      refine SubgroupFunctor.ext fun U => Subgroup.ext fun x => ?_
      have : IsIso a.hom.hom.hom := (Grp.forget _).map_isIso a.hom
      rw [SubgroupFunctor.mem_comap, mem_endomorphismFixedSubgroup,
        mem_endomorphismFixedSubgroup, Category.assoc, ← Grp.comp_hom_hom, ← ha,
        Grp.comp_hom_hom, ← Category.assoc, cancel_mono]
    rw [Iso.symm_inv, e] at h
    exact h
  commutative := m.commutative
  torus := m.torus

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem sqrtDiscriminant_transport [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {θ : G ≅ G} {p q : rationalPoints G} (a : G ≅ G)
    (ha : (adjointAt θ q).hom ≫ a.hom = a.hom ≫ (adjointAt θ p).hom) :
    sqrtDiscriminant θ q = sqrtDiscriminant θ p := by
  have hd := movingDet_congr (adjointDifferential θ q) (adjointDifferential θ p)
    (Lie.targetEquiv a F) (by
      intro v
      apply Additive.toMul.injective
      apply Subtype.ext
      simp only [Lie.targetEquiv_apply, adjointDifferential, lieKernelTargetLinear_val,
        Category.assoc, ← Grp.comp_hom_hom, ha])
  unfold sqrtDiscriminant sqrtMovingDet
  rw [hd]

namespace SourceLevi

/-- Test containment in a closed subgroup on the dense rational points
of a connected reductive group over the local field. -/
private theorem factor [IsAffineHom H.X.hom] (hH : IsConnectedReductive H)
    (i j : H ⟶ G) (hj : IsClosedSubgroup j)
    (h : ∀ x : rationalPoints H, ∃ y : rationalPoints H,
      y ≫ j.hom.hom = x ≫ i.hom.hom) : ∃ a : H ⟶ H, a ≫ j = i := by
  have : Smooth H.X.hom := hH.smooth
  have : ConnectedSpace H.X.left := hH.connectedSpace
  have : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ H.X.hom
  let f := i.hom.hom.left
  let g := j.hom.hom.left
  let p := pullback.fst f g
  have : IsClosedImmersion g := hj
  have hr : Set.range p = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hd := hasDenseRationalPoints_of_localField F H
    apply closure_minimal _ p.isClosedEmbedding.isClosed_range (hd x)
    refine Set.iUnion_subset fun z t ht => ?_
    obtain ⟨u, rfl⟩ := ht
    obtain ⟨y, hy⟩ := h z
    rw [Scheme.Pullback.range_fst]
    exact ⟨y.left u, congrArg (fun q : rationalPoints G => q.left u) hy⟩
  have : Surjective p := ⟨Set.range_eq_univ.mp hr⟩
  have : IsIso p := isIso_of_isClosedImmersion_of_surjective p
  let a := inv p ≫ pullback.snd f g
  have ha : a ≫ g = f := by
    dsimp only [a, p]
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  let b : H.X ⟶ H.X := Over.homMk a (by
    rw [← Over.w j.hom.hom, ← Category.assoc, ha, Over.w j.hom.hom]
    exact Over.w i.hom.hom)
  have hb : b ≫ j.hom.hom = i.hom.hom := Over.OverMorphism.ext ha
  have rep : (SubgroupFunctor.range j).IsRepresentedBy j := ⟨hj.mono_overHom, rfl⟩
  have le : SubgroupFunctor.range i ≤ SubgroupFunctor.range j := by
    rintro U x ⟨y, rfl⟩
    change U ⟶ H.X at y
    refine ⟨y ≫ b, ?_⟩
    change (y ≫ b) ≫ j.hom.hom = y ≫ i.hom.hom
    rw [Category.assoc, hb]
  exact ⟨_, rep.factorHom_comp i le⟩

variable {X M : SourceSpace F} (L : SourceLevi X M)

private theorem restriction (n : L.rationalNormalizer) :
    ∃ a : M.G ⟶ M.G, a ≫ L.L.levi ≫ L.L.incl =
      (L.L.levi ≫ L.L.incl) ≫ (X.G.innerIso n.val).hom := by
  apply factor M.D.reductive _ _ L.L.leviClosed
  intro x
  refine ⟨L.groupMap n⁻¹ x, ?_⟩
  conv_rhs => rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  change rationalPoints.map (L.L.levi ≫ L.L.incl) _ =
    n.val * rationalPoints.map (L.L.levi ≫ L.L.incl) x * n.val⁻¹
  rw [← L.L.points, ← L.L.points, L.groupMap_spec, Subgroup.coe_inv, inv_inv]

/-- Ordinary conjugation by a rational normalizer element restricts to
an algebraic automorphism of the Levi. -/
theorem algebraic (n : L.rationalNormalizer) :
    ∃ a : M.G ≅ M.G, a.hom ≫ L.L.levi ≫ L.L.incl =
      (L.L.levi ≫ L.L.incl) ≫ (X.G.innerIso n.val).hom := by
  have : Mono (L.L.levi ≫ L.L.incl) :=
    (Grp.forget _).mono_of_mono_map L.L.leviClosed.mono_overHom
  obtain ⟨a, ha⟩ := L.restriction n
  obtain ⟨b, hb⟩ := L.restriction n⁻¹
  rw [Subgroup.coe_inv, innerIso_inv_hom] at hb
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply (cancel_mono (L.L.levi ≫ L.L.incl)).mp
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply (cancel_mono (L.L.levi ≫ L.L.incl)).mp
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem intertwines (n : L.rationalNormalizer) (y : rationalPoints M.G) :
    ∃ a : M.G ≅ M.G, (adjointAt M.α (L.twistedMap n y)).hom ≫ a.hom =
      a.hom ≫ (adjointAt M.α y).hom := by
  obtain ⟨a, ha⟩ := L.algebraic n
  have : Mono (L.L.levi ≫ L.L.incl) :=
    (Grp.forget _).mono_of_mono_map L.L.leviClosed.mono_overHom
  refine ⟨a, (cancel_mono (L.L.levi ≫ L.L.incl)).mp ?_⟩
  rw [Category.assoc, ha, ← Category.assoc, L.L.leviSquare, L.twistedMap_spec,
    Category.assoc (L.L.levi ≫ L.L.incl), adjointAt_conj, ← Category.assoc, ← ha,
    Category.assoc, ← L.L.leviSquare, Category.assoc]

/-- Preservation of the common regular rows and their Levi discriminants. -/
theorem regular (n : L.rationalNormalizer) (q : L.L.regular) : ∃ r : L.L.regular,
    r.val.val = L.twistedMap n q.val.val ∧
    sqrtDiscriminant M.α r.val.val = sqrtDiscriminant M.α q.val.val := by
  obtain ⟨a, ha⟩ := L.intertwines n q.val.val
  have m := (M.D.model q.val).transport a ha
  have up : Nonempty (RegularModel X.α (L.L.chart.j (L.twistedMap n q.val.val))) := by
    rw [L.twistedMap_spec]
    exact ⟨(X.D.model (L.L.ambient q)).transport (X.G.innerIso n.val)
      (adjointAt_conj X.α n.val (L.L.ambient q).val)⟩
  exact ⟨⟨⟨_, ⟨m⟩⟩, up⟩, rfl, sqrtDiscriminant_transport a ha⟩

end SourceLevi
end Langlands.Endoscopy.SimultaneousTransfer
