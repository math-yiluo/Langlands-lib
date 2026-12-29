import Langlands.Stabilization.Geometric.UnipotentRawProjection
import Langlands.Stabilization.Geometric.UnipotentIntegralProjectionProof

/-! # Evaluation of the projected raw invariant on unipotent classes -/

noncomputable section

open Filter Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {D : DistributionBasis χ S T}
    {K : ∀ i, Levels (G.component i).G} {e : D.Γ}

private def singleRow (hK : ∀ i, HyperspecialOutside S (K i))
    (he : e ∈ D.Γunip) (y : InvariantRow D) (hy : y.label = e)
    (hm : y.rep.pair.Meets S (K y.rep.i)) : InvariantExpansion D e K where
  I := PUnit.{u+1}
  row := fun _ => y
  label := fun _ => hy
  meets := fun _ => hm
  unique := fun _ _ _ => Subsingleton.elim _ _
  covers := by
    intro p hp _
    have hy' : y.label ∈ D.Γunip := hy ▸ he
    have hp' : D.orbital p.orbitalClass ∈ D.Γunip := hp ▸ he
    refine ⟨PUnit.unit, ?_⟩
    apply ((unipotentCentralProjection.{u,0,0,0,0} q D K hK).1 y.rep hy').2.2.2 p hp' |>.mpr
    exact ((unipotentClass D K hK y.rep hy').2.2.2.2.2.2.1 p hp').mp (hy.trans hp.symm)

private def emptyRows (hK : ∀ i, HyperspecialOutside S (K i))
    (he : e ∈ D.Γunip) (hn : e ∉ D.Γell) : InvariantExpansion D e K where
  I := PEmpty.{u+1}
  row := fun j => nomatch j
  label := fun j => nomatch j
  meets := fun j => nomatch j
  unique := fun j => nomatch j
  covers := by
    rintro p rfl _
    exact (hn (unipotentClass D K hK p he).2.1).elim

private theorem rowMass (hK : ∀ i, HyperspecialOutside S (K i))
    (a : RawInvariant χ S) (y : InvariantRow D) (hy : y.label ∈ D.Γunip)
    (hr : a.Realized y) : y.mass K = a y.rep y.measure * (y.ratio : ℂ) := by
  have hu := ((unipotentCentralProjection.{u,0,0,0,0} q D K hK).1 y.rep hy).2.2.1
  unfold RawInvariant.Realized at hr
  simp only [InvariantRow.mass, hu, Nat.cast_one, inv_one, one_mul, hr]

private theorem projection_iff (hK : ∀ i, HyperspecialOutside S (K i))
    (hm : ∀ p : RationalOrbit χ S, D.orbital p.orbitalClass ∈ D.Γunip →
      p.pair.Meets S (K p.i)) (he : e ∈ D.Γunip)
    (hs : ∀ Y : InvariantExpansion D e K, Subsingleton Y.I ∧ (Nonempty Y.I ↔ e ∈ D.Γell))
    (a : RawInvariant χ S) (C : CoefficientFamilies.{u,v,w,r} D) :
    a.Projection C e K ↔
      (e ∈ D.Γell → ∃ p : RationalOrbit χ S, D.orbital p.orbitalClass = e ∧
        ∃ m r, p.HasOrbitalRatio D m r) ∧
      (e ∉ D.Γell → C.aEll e = 0) ∧
      ∀ p : RationalOrbit χ S, D.orbital p.orbitalClass = e →
        ∀ m r, p.HasOrbitalRatio D m r → C.aEll e = a p m * (r : ℂ) := by
  constructor
  · intro ha
    obtain ⟨Y, hY⟩ := ha.finite
    refine ⟨fun hell => ?_, fun hn => ?_, fun p hp m r hr => ?_⟩
    · obtain ⟨j⟩ := (hs Y).2.mpr hell
      exact ⟨(Y.row j).rep, Y.label j, _, _, (Y.row j).realizes⟩
    · exact (ha.projects Y hY).trans (Finset.sum_eq_zero fun j _ =>
        (hn ((hs Y).2.mp ⟨j⟩)).elim)
    · let y : InvariantRow D := ⟨p, m, r, hr, a p m⟩
      let X := singleRow hK he y hp (hm p (hp ▸ he))
      refine Eq.trans (ha.projects X (fun _ => rfl)) ?_
      let j : X.I := PUnit.unit
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk =>
        (hk ((hs X).1.elim k j)).elim)]
      exact rowMass hK a y (show D.orbital p.orbitalClass ∈ D.Γunip from hp ▸ he) rfl
  rintro ⟨hex, hz, hr⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases hell : e ∈ D.Γell
    · obtain ⟨p, hp, m, r, h⟩ := hex hell
      let y : InvariantRow D := ⟨p, m, r, h, a p m⟩
      exact ⟨singleRow hK he y hp (hm p (hp ▸ he)), fun _ => rfl⟩
    · exact ⟨emptyRows hK he hell, fun j => PEmpty.elim j⟩
  · intro y hy _
    have hy' : y.label ∈ D.Γunip := hy ▸ he
    have hw := (unipotentClass D K hK y.rep hy').2.2.2.1
    have hu := ((unipotentCentralProjection.{u,0,0,0,0} q D K hK).1 y.rep hy').2.1
    exact ⟨a y.rep y.measure, by simp only [hw, hu, Nat.cast_one, inv_one, mul_one, one_mul]⟩
  · intro Y hY
    unfold InvariantExpansion.Projects
    by_cases hell : e ∈ D.Γell
    · obtain ⟨j⟩ := (hs Y).2.mpr hell
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk =>
        (hk ((hs Y).1.elim k j)).elim)]
      exact (hr _ (Y.label j) _ _ (Y.row j).realizes).trans
        (rowMass hK a (Y.row j) (by rw [Y.label j]; exact he) (hY j)).symm
    · exact (hz hell).trans (Finset.sum_eq_zero fun j _ => (hell ((hs Y).2.mp ⟨j⟩)).elim).symm

private theorem coord_sum {B : Type t} [Fintype B] (P : D.UnipotentLifts B)
    (hinj : Function.Injective fun x => D.orbital (P.rep x).orbitalClass)
    (b : B → ℂ) (x : B) :
    (∑ y, b y * P.coord (D.orbital (P.rep x).orbitalClass) y) = b x * (P.ratio x : ℂ) := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [DistributionBasis.UnipotentLifts.coord]
  · intro y _ h
    have hn : D.orbital (P.rep y).orbitalClass ≠ D.orbital (P.rep x).orbitalClass :=
      fun he => h (hinj he)
    simp [DistributionBasis.UnipotentLifts.coord, hn]

theorem unipotentRawProjection : UnipotentRawProjectionStatement.{u,v,w,r,t} := by
  intro F _ _ G S K hS hK hle hf Q q χ T D a C
  have h := (unipotentIntegralProjection.{u,v,w,r,t} K hS hK hle hf).2 q D
  have hiff (e : D.Γ) (he : e ∈ D.Γunip) := projection_iff hK h.1 he
    (fun Y => ⟨(h.2 e he Y).1, (h.2 e he Y).2.1⟩) a C
  refine ⟨hiff, ?_⟩
  intro hC hpr
  obtain ⟨_, hlift⟩ := (unipotentLabelEquivalence D).2 K hK
  have hall (e : D.Γ) (he : e ∈ D.Γunip) : a.Projection C e K := by
    by_cases hell : e ∈ D.Γell
    · obtain ⟨p, _, hp⟩ := (hlift ⟨e, hell, he⟩).1
      apply hpr e ⟨hell, he⟩
      change D.orbital p.orbitalClass = e at hp
      rw [← hp]
      exact (unipotentClass D K hK p (hp ▸ he)).2.2.1
    · apply (hiff e he).mpr
      refine ⟨fun he' => (hell he').elim, fun _ => ?_, fun p hp => ?_⟩
      · exact by_contra fun hn => hell (hC.1 e hn).1
      · exact (hell (hp ▸ (unipotentClass D K hK p (hp ▸ he)).2.1)).elim
  refine ⟨hall, ?_⟩
  intro B _ P E hE b
  have hinj : Function.Injective fun x => D.orbital (P.rep x).orbitalClass := by
    intro x y hxy
    have hf := ((unipotentClass D K hK _ (P.unip x)).2.2.2.2.2.2.1 _ (P.unip y)).mp hxy
    exact E.injective (Subtype.ext ((hE x).trans (hf.trans (hE y).symm)))
  have hval (x : B) := ((hiff _ (P.unip x)).mp (hall _ (P.unip x))).2.2
    (P.rep x) rfl _ _ (P.realizes x)
  constructor
  · intro hb x
    apply mul_right_cancel₀ (P.ratio x).ne_zero
    exact (coord_sum P hinj b x).symm.trans ((hb _ (P.unip x)).symm.trans (hval x))
  · intro hb e he
    by_cases hell : e ∈ D.Γell
    · obtain ⟨p, _, hp⟩ := (hlift ⟨e, hell, he⟩).1
      change D.orbital p.orbitalClass = e at hp
      obtain ⟨x, hx⟩ := E.surjective ⟨p.unipotentFactorClass, p.factorClass_mem⟩
      have hx' : D.orbital (P.rep x).orbitalClass = e := by
        refine Eq.trans ?_ hp
        apply ((unipotentClass D K hK _ (P.unip x)).2.2.2.2.2.2.1 p (hp ▸ he)).mpr
        exact (hE x).symm.trans (congrArg Subtype.val hx)
      rw [← hx']
      unfold DistributionBasis.UnipotentLifts.ProjectsAt
      rw [coord_sum P hinj b x, hb x]
      exact hval x
    · refine Eq.trans (((hiff e he).mp (hall e he)).2.1 hell) (Finset.sum_eq_zero ?_).symm
      intro x _
      have hn : D.orbital (P.rep x).orbitalClass ≠ e := by
        intro hx
        exact hell (hx ▸ (unipotentClass D K hK _ (P.unip x)).2.1)
      simp [DistributionBasis.UnipotentLifts.coord, hn]

end Langlands.Stabilization.Geometric
