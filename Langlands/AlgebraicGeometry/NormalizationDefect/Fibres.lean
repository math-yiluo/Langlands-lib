import Langlands.AlgebraicGeometry.NormalizationDefect.Sections
import Langlands.AlgebraicGeometry.NormalizationGeometricPointsProof
import Langlands.AlgebraicGeometry.NormalizationActionProof
import Langlands.AlgebraicGeometry.SimultaneousNormalizationFibers

/-! # Comparison of normalized fibres and their lifted actions -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.AlgebraicGeometry.Defect

variable {Y A S : Scheme.{u}} {y : Y ⟶ A} {G : Type v} [Group G]
  (ρ : G →* Aut (Over.mk y)) (b : S ⟶ A)

def changedAction : G →* Aut (pullback y b) :=
  ((Over.forget _).mapAut ((Over.pullback b).obj (Over.mk y))).comp
    (((Over.pullback b).mapAut (Over.mk y)).comp ρ)

@[reassoc]
lemma changed_fst (g : G) : (changedAction ρ b g).asIso.hom ≫ pullback.fst y b =
    pullback.fst y b ≫ (ρ g).asIso.hom.left := by
  change pullback.lift (pullback.fst y b ≫ (ρ g).asIso.hom.left) (pullback.snd y b) _ ≫
    pullback.fst y b = _
  exact pullback.lift_fst _ _ _

@[reassoc]
lemma changed_snd (g : G) : (changedAction ρ b g).asIso.hom ≫ pullback.snd y b =
    pullback.snd y b := Over.w ((Over.pullback b).map (ρ g).asIso.hom)

variable {ρ b} (M : EquivariantNormalizationFamily ρ b)

def lifted : G →* Aut M.family.Z := ((Over.forget _).mapAut _).comp M.action

@[reassoc]
lemma lifted_comm (g : G) : (lifted M g).asIso.hom ≫ M.family.ξ =
    M.family.ξ ≫ (changedAction ρ b g).asIso.hom := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, changed_fst, ← Category.assoc M.family.ξ]
    exact M.equivariant g
  · rw [Category.assoc, Category.assoc, changed_snd]
    exact Over.w (M.action g).asIso.hom

variable (K : Type u) [Field K] (t : Spec (.of K) ⟶ S)

abbrev fibreMap := (pullbackLeftPullbackSndIso y b t).inv ≫
  pullback.fst (pullback.snd y b) t

lemma fibreMap_comm (g : G) :
    (fibreAction y ρ K (t ≫ b) g).asIso.hom ≫ fibreMap (y := y) (b := b) K t =
      fibreMap (y := y) (b := b) K t ≫ (changedAction ρ b g).asIso.hom := by
  apply pullback.hom_ext
  · simp only [fibreMap, Category.assoc, changed_fst, pullbackLeftPullbackSndIso_inv_fst,
      pullbackLeftPullbackSndIso_inv_fst_assoc, fibreAction_fst]
  · simp only [fibreMap, Category.assoc, changed_snd, pullbackLeftPullbackSndIso_inv_fst_snd,
      fibreAction_hom_assoc]

private lemma reduced {X : Scheme.{u}} (q : X ⟶ Spec (.of K)) (hq : IsReducedCurveFamily q) :
    IsReduced X := by
  let s := genericPoint (Spec (.of K))
  have := isIso_fromSpecResidueField_of_field K s
  have : IsIso (q.fiberι s) := by
    change IsIso (pullback.fst q ((Spec (.of K)).fromSpecResidueField s))
    infer_instance
  have := (hq.2.2 s).1
  exact isReduced_of_isOpenImmersion (inv (q.fiberι s))

variable {Z : Scheme.{u}} {ξ : Z ⟶ pullback y (t ≫ b)}

lemma compare_normalization [IsAlgClosed K] (hb : IsReducedCurveFamily (pullback.snd y b))
    (ht : IsReducedCurveFamily (pullback.snd y (t ≫ b))) (hξ : IsCurveNormalization ξ) :
    ∃ e : Z ≅ pullback (M.family.ξ ≫ pullback.snd y b) t,
      e.hom ≫ normalizationBaseChange (pullback.snd y b) M.family.ξ t =
        ξ ≫ (pullbackLeftPullbackSndIso y b t).inv := by
  let i := pullbackLeftPullbackSndIso y b t
  let δ := normalizationBaseChange (pullback.snd y b) M.family.ξ t
  have hδ : IsCurveNormalization δ := (simultaneousNormalizationFibers _ _ _ _ _ hb
    M.family.normalization).2.2 K t
  have := ht.1.isProper
  have : AlgebraicGeometry.IsNoetherian (pullback y (t ≫ b)) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd y (t ≫ b))
  have : AlgebraicGeometry.IsNoetherian (pullback (pullback.snd y b) t) :=
    isNoetherian_of_locallyOfFiniteType i.hom
  have := reduced K _ ht
  have := hδ.1
  have h : IsCurveNormalization (δ ≫ i.hom) := (isCurveNormalization_iff _).mpr
    ⟨inferInstance, hδ.2.1, hδ.isBirational.comp (isBirational_of_iso i)⟩
  obtain ⟨e, he, -⟩ := hξ.existsUnique_iso h
  exact ⟨e, (Iso.eq_comp_inv i).mpr (by rw [Category.assoc]; exact he)⟩

/-- A generic-point preserving map into the fibre has at most one lift to
its normalization, even if the lift is given as a map to the total space. -/
lemma unique_over_fibre [IsAlgClosed K] [IsNormal Z]
    (hb : IsReducedCurveFamily (pullback.snd y b))
    (ht : IsReducedCurveFamily (pullback.snd y (t ≫ b))) (f : Z ⟶ pullback y (t ≫ b))
    (hf : ∀ η : genericPoints Z, f η.1 ∈ genericPoints ↥(pullback y (t ≫ b) : Scheme))
    (p q : Z ⟶ M.family.Z) (hp : p ≫ M.family.ξ = f ≫ fibreMap K t)
    (hq : q ≫ M.family.ξ = f ≫ fibreMap K t) : p = q := by
  let i := pullbackLeftPullbackSndIso y b t
  let δ := normalizationBaseChange (pullback.snd y b) M.family.ξ t
  have hδ : IsCurveNormalization δ := (simultaneousNormalizationFibers _ _ _ _ _ hb
    M.family.normalization).2.2 K t
  have := ht.1.isProper
  have : AlgebraicGeometry.IsNoetherian (pullback y (t ≫ b)) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd y (t ≫ b))
  have : AlgebraicGeometry.IsNoetherian (pullback (pullback.snd y b) t) :=
    isNoetherian_of_locallyOfFiniteType i.hom
  have lift (a : Z ⟶ M.family.Z) (ha : a ≫ M.family.ξ = f ≫ fibreMap K t) :
      ∃ c : Z ⟶ pullback (M.family.ξ ≫ pullback.snd y b) t, c ≫ δ = f ≫ i.inv ∧
        c ≫ pullback.fst (M.family.ξ ≫ pullback.snd y b) t = a := by
    have h : a ≫ M.family.ξ ≫ pullback.snd y b = (f ≫ pullback.snd y (t ≫ b)) ≫ t := by
      rw [← Category.assoc, ha]
      simp only [fibreMap, Category.assoc, pullbackLeftPullbackSndIso_inv_fst_snd]
    refine ⟨pullback.lift _ _ h, ?_, pullback.lift_fst ..⟩
    apply pullback.hom_ext
    · rw [Category.assoc, show δ ≫ _ = _ from
        (fst_comp_eq_normalizationBaseChange_comp_fst _ _ _).symm,
        pullback.lift_fst_assoc, ha, Category.assoc]
    · simp only [δ, normalizationBaseChange, Category.assoc, pullback.map,
        Category.comp_id, pullback.lift_snd, i, pullbackLeftPullbackSndIso_inv_snd_snd]
  obtain ⟨a, ha, ra⟩ := lift p hp
  obtain ⟨c, hc, rc⟩ := lift q hq
  have he : a = c := (hδ.existsUnique_lift (f ≫ i.inv)
    (fun η => i.inv.homeomorph.mem_genericPoints (hf η))).unique ha hc
  rw [← ra, he, rc]

lemma compare_lift [IsAlgClosed K] (hb : IsReducedCurveFamily (pullback.snd y b))
    (ht : IsReducedCurveFamily (pullback.snd y (t ≫ b))) (hξ : IsCurveNormalization ξ)
    (p : Z ⟶ M.family.Z) (hp : p ≫ M.family.ξ = ξ ≫ fibreMap K t)
    (σ : G →* Aut Z)
    (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (fibreAction y ρ K (t ≫ b) g).asIso.hom) (g : G) :
    (σ g).asIso.hom ≫ p = p ≫ (lifted M g).asIso.hom := by
  have := ht.1.isProper
  have : AlgebraicGeometry.IsNoetherian (pullback y (t ≫ b)) :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd y (t ≫ b))
  have := hξ.2.1
  let a := (fibreAction y ρ K (t ≫ b) g).asIso.hom
  refine unique_over_fibre M K t hb ht (ξ ≫ a)
    (fun η => a.homeomorph.mem_genericPoints (hξ.isBirational.bijOn.mapsTo η.2)) _ _ ?_ ?_
  · rw [Category.assoc, hp, ← Category.assoc, hσ]
  · rw [Category.assoc, lifted_comm, ← Category.assoc, hp, Category.assoc ξ, Category.assoc ξ a, ← fibreMap_comm]

end Langlands.AlgebraicGeometry.Defect
