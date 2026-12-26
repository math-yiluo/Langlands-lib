import Langlands.Stabilization.Geometric.UnipotentCentralProjection
import Langlands.Stabilization.Geometric.UnipotentClassProof

/-! # Single-level projection of a raw unipotent expansion -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open GroupScheme Global Descent

attribute [local instance] GeometricTests.partTopology

private theorem central_neutral_range {k : Type u} [Field k] [CharZero k]
    {M : GroupScheme (Spec (CommRingCat.of k))} (hM : IsConnectedReductive M)
    {Z : CommGroupScheme (Spec (CommRingCat.of k))} {i : Z.toGrp ⟶ M} (hi : IsCentral i)
    (z : rationalPoints Z.toGrp) (g : rationalPoints M) :
    g ∈ (rationalPoints.map (neutralι hM (rationalPoints.map i z))).range := by
  let x := rationalPoints.map i z
  have htop : M.pointCentralizer x = ⊤ := by
    ext T y
    rw [M.mem_pointCentralizer]
    refine iff_of_true ?_ (Subgroup.mem_top _)
    change y * (toUnit T ≫ z ≫ i.hom.hom) = (toUnit T ≫ z ≫ i.hom.hom) * y
    rw [← Category.assoc]
    exact (commute_of_mem_center (hi T (toUnit T ≫ z)) y).symm.eq
  have hrep : (M.pointCentralizer x).IsRepresentedBy (𝟙 M) :=
    ⟨inferInstance, (SubgroupFunctor.range_id M).trans htop.symm⟩
  have hn := ConnectedCentralizer.neutral_represents hM x
    (ConnectedCentralizer.reductive hM x hrep hM)
  let e := hn.isoOfIsRepresentedBy hrep
  have he : e.hom = neutralι hM x := by
    simpa only [Category.comp_id] using hn.isoOfIsRepresentedBy_hom_comp hrep
  change g ∈ (rationalPoints.map (neutralι hM x)).range
  rw [← he]
  refine ⟨rationalPoints.map e.inv g, ?_⟩
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
    e.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {S : Finset (Place F)} {T : GeometricTests χ S} {D : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G}

private theorem all_in_neutral {i : G.Index} {s : (G.component i).points}
    (Z : GlobalCentralTorus G) (z : rationalPoints Z.Z.toGrp)
    (hs : rationalPoints.map (Z.embed i) z = s) :
    ∀ g, RationalPair.InNeutral S G i s g := by
  subst s
  intro g v
  have he := congrFun (Z.embedAt_rationalAt S i z) v
  let j := G.indices S i v
  exact Eq.mp (congrArg (fun x : ((G.localGroup v.val).component j).points =>
    g v ∈ (rationalPoints.map (neutralι ((G.localGroup v.val).component j).reductive x)).range) he)
    (central_neutral_range _ ((Z.localTorus v.val).central j) (Z.rationalAt S z v) (g v))

private theorem pair_cards {i : G.Index} {s : (G.component i).points}
    (p : RationalPair G i s) (Z : CentralTorus G.toMultipleGroup)
    (L : Levels (G.component i).G)
    (hc : Nat.card (RationalComponents (G.component i).reductive s) = 1)
    (hu : classStabilizer (Z.central i) s = ⊥) :
    Nat.card (p.stabilizer S) = 1 ∧ Nat.card (p.unitStabilizer S Z L) = 1 := by
  have hconj : p.ConjugateBy S 1 p := by
    refine ⟨1, fun v => Subgroup.one_mem _, ?_⟩
    simp
  constructor
  · have : Subsingleton (RationalComponents (G.component i).reductive s) :=
      (Nat.card_eq_one_iff_unique.mp hc).1
    refine Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨_, 1, rfl, ?_⟩⟩⟩
    rwa [map_one]
  · have hunit : p.unitStabilizer S Z L = {1} := by
      ext z
      constructor
      · rintro ⟨_, g, hg, _⟩
        have hz : z ∈ classStabilizer (Z.central i) s := ⟨g, hg⟩
        rw [hu] at hz
        exact hz
      · rintro (rfl : z = 1)
        exact ⟨Subgroup.one_mem _, 1, by simp, hconj⟩
    rw [hunit]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

private def classOfPair (S : Finset (Place F)) (p : RationalPairs G) :
    Σ i, ConjClasses (G.ComponentPoints S (G.indices S i)) :=
  ⟨p.1, ConjClasses.mk (p.2.2.unipotentAt S)⟩

private theorem same_iff_class {i j : G.Index} {s : (G.component i).points}
    {s' : (G.component j).points} (p : RationalPair G i s) (p' : RationalPair G j s')
    (hs : ∃ z ∈ centralUnits S (q.kernel.embed i) (K i),
      rationalPoints.map (q.kernel.embed i) z = s)
    (hs' : ∃ z ∈ centralUnits S (q.kernel.embed j) (K j),
      rationalPoints.map (q.kernel.embed j) z = s')
    (hn : ∀ g, RationalPair.InNeutral S G j s' g) :
    SameRationalClass q S K ⟨i, s, p⟩ ⟨j, s', p'⟩ ↔
      classOfPair S ⟨i, s, p⟩ = classOfPair S ⟨j, s', p'⟩ := by
  constructor
  · rintro ⟨z, hz, g, hg, t, ht, hu⟩
    exact congrArg (Sigma.mk i) (ConjClasses.mk_eq_mk_iff_isConj.mpr
      (isConj_iff.mpr ⟨t * G.rationalAt S i g, hu⟩))
  · intro he
    obtain rfl : i = j := congrArg Sigma.fst he
    have hcl : ConjClasses.mk (p.unipotentAt S) = ConjClasses.mk (p'.unipotentAt S) :=
      eq_of_heq (Sigma.mk.inj he).2
    obtain ⟨t, ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcl)
    obtain ⟨z, hz, ez⟩ := hs
    obtain ⟨w, hw, ew⟩ := hs'
    refine .of_conj (w * z⁻¹) (Subgroup.mul_mem _ hw (Subgroup.inv_mem _ hz)) 1 ?_ t (hn t) ?_
    · rw [map_mul, map_inv, ez, ew, inv_one, one_mul, mul_one, inv_mul_cancel_right]
    · rwa [map_one, mul_one, MulAut.conj_apply]

private theorem has_unit (hK : ∀ i, HyperspecialOutside S (K i))
    (p : RationalOrbit χ S) (hp : D.orbital p.orbitalClass ∈ D.Γunip) :
    ∃ z ∈ centralUnits S (q.globalKernel.embed p.i) (K p.i),
      rationalPoints.map (q.globalKernel.embed p.i) z = p.s := by
  have h := rationalUnipotentOrbit D p (K p.i) (hK p.i)
  obtain ⟨z, hz, _⟩ := h.1.mp hp
  exact ⟨z.val, z.property, (h.2.2 z.val hz).1⟩

private theorem class_comparison (hK : ∀ i, HyperspecialOutside S (K i))
    (p : RationalOrbit χ S) (hp : D.orbital p.orbitalClass ∈ D.Γunip) :
    (∀ g, RationalPair.InNeutral S G p.i p.s g) ∧
    Nat.card (p.pair.stabilizer S) = 1 ∧
    Nat.card (p.pair.unitStabilizer S q.kernel (K p.i)) = 1 ∧
    ∀ p' : RationalOrbit χ S, D.orbital p'.orbitalClass ∈ D.Γunip →
      (SameRationalClass q S K ⟨p.i, p.s, p.pair⟩ ⟨p'.i, p'.s, p'.pair⟩ ↔
        p.unipotentFactorClass = p'.unipotentFactorClass) := by
  obtain ⟨z, hz, ez⟩ := has_unit hK p hp
  have h := unipotentClass D K hK p hp
  have hc : Nat.card (RationalComponents (G.component p.i).reductive p.s) = 1 := by
    rw [← ez]
    exact (centralUnitWeight (G.component p.i).reductive (q.globalKernel.embed p.i)
      (q.globalKernel.central p.i) z).2.2.2.1
  have hu : classStabilizer (q.kernel.central p.i) p.s = ⊥ := by
    rw [← q.kernel_eq]
    exact h.2.2.2.2.2.1
  have hm := pair_cards (S := S) p.pair q.kernel (K p.i) hc hu
  refine ⟨all_in_neutral q.globalKernel z ez, hm.1, hm.2, ?_⟩
  intro p' hp'
  obtain ⟨w, hw, ew⟩ := has_unit hK p' hp'
  apply same_iff_class p.pair p'.pair _ _ (all_in_neutral q.globalKernel w ew)
  · rw [← q.kernel_eq]
    exact ⟨z, hz, ez⟩
  · rw [← q.kernel_eq]
    exact ⟨w, hw, ew⟩

private theorem label_iff_factor (hK : ∀ i, HyperspecialOutside S (K i))
    (p p' : RationalOrbit χ S) (hp : D.orbital p.orbitalClass ∈ D.Γunip)
    (hp' : D.orbital p'.orbitalClass ∈ D.Γunip) :
    D.orbital p.orbitalClass = D.orbital p'.orbitalClass ↔
      p.unipotentFactorClass = p'.unipotentFactorClass :=
  (unipotentClass D K hK p hp).2.2.2.2.2.2.1 p' hp'

private theorem mass_eq (hK : ∀ i, HyperspecialOutside S (K i))
    (y : InvariantRow D) (hy : y.label ∈ D.Γunip)
    {B : Type t} (P : D.UnipotentLifts B) (a : B → ℂ) (b : B)
    (hb : y.rep.unipotentFactorClass = (P.rep b).unipotentFactorClass)
    (hm : y.FromUnipotent K P a b) :
    y.mass K = a b * (P.ratio b : ℂ) := by
  obtain ⟨z, hz, hraw⟩ := hm
  have hl := (label_iff_factor hK y.rep (P.rep b) hy (P.unip b)).mpr hb
  have hr : y.rep.HasOrbitalRatio D y.measure (z * P.ratio b) := by
    refine ⟨y.realizes.represents, y.realizes.integrable, ?_⟩
    intro f
    rw [hz, (P.realizes b).value_eq, hl, Units.val_mul, mul_assoc]
  have hc := class_comparison hK y.rep hy
  have hw := (unipotentClass D K hK y.rep hy).2.2.2.1
  rw [InvariantRow.mass, hraw, hc.2.1, hc.2.2.1, hw, Nat.cast_one, inv_one,
    one_mul, one_mul, one_mul, y.realizes.unique hr, Units.val_mul, ← mul_assoc,
    div_mul_cancel₀ _ z.ne_zero]

/-- At a unipotent label there is at most one simultaneous class.
The central projection on this fibre agrees with the scaled raw expansion. -/
theorem unipotentCentralProjection : UnipotentCentralProjectionStatement.{u,v,w,r,t} := by
  intro F _ _ G Q q χ S T D K hK
  refine ⟨class_comparison hK, ?_⟩
  intro e he Y
  have hu (j : Y.I) : D.orbital (Y.row j).rep.orbitalClass ∈ D.Γunip := by
    change (Y.row j).label ∈ D.Γunip
    rwa [Y.label]
  have hs : Subsingleton Y.I := by
    constructor
    intro i j
    apply Y.unique i j
    apply ((class_comparison hK _ (hu i)).2.2.2 _ (hu j)).mpr
    exact (label_iff_factor hK _ _ (hu i) (hu j)).mp ((Y.label i).trans (Y.label j).symm)
  refine ⟨hs, ?_, ?_⟩
  · constructor
    · rintro ⟨j⟩
      exact ⟨(Y.row j).rep, Y.label j, Y.meets j⟩
    · rintro ⟨p, hp, hm⟩
      obtain ⟨j, _⟩ := Y.covers p hp hm
      exact ⟨j⟩
  intro B _ P a C hC hmeet hdist hcover hraw
  apply (P.projectsAt_iff C a e).mpr
  refine Eq.trans hC ?_
  by_cases hex : ∃ b, D.orbital (P.rep b).orbitalClass = e ∧ a b ≠ 0
  · obtain ⟨b, hb, ha⟩ := hex
    obtain ⟨j, hj⟩ := Y.covers (P.rep b) hb (hmeet b ha)
    have hf := ((class_comparison hK _ (hu j)).2.2.2 _ (P.unip b)).mp hj
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun i _ hi =>
      (hi (hs.elim i j)).elim)]
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)]
    · exact mass_eq hK (Y.row j) (hu j) P a b hf (hraw j b hf)
    intro c hc hcb
    have hzero : a c = 0 := by
      by_contra hn
      apply hcb
      apply hdist c b hn ha
      exact (label_iff_factor hK _ _ (P.unip c) (P.unip b)).mp
        ((Finset.mem_filter.mp hc).2.trans hb.symm)
    rw [hzero, zero_mul]
  · have hz (b : B) (hb : D.orbital (P.rep b).orbitalClass = e) : a b = 0 :=
      Classical.byContradiction fun hn => hex ⟨b, hb, hn⟩
    refine Eq.trans (Finset.sum_eq_zero ?_) (Finset.sum_eq_zero ?_).symm
    · intro j _
      by_cases h : (Y.row j).raw = 0
      · rw [InvariantRow.mass, h, mul_zero, zero_mul]
      obtain ⟨b, hb⟩ := hcover j h
      have hl := (label_iff_factor hK _ _ (hu j) (P.unip b)).mpr hb
      rw [mass_eq hK _ (hu j) P a b hb (hraw j b hb),
        hz b (hl.symm.trans (Y.label j)), zero_mul]
    · intro b hb
      rw [hz b (Finset.mem_filter.mp hb).2, zero_mul]

end Langlands.Stabilization.Geometric
