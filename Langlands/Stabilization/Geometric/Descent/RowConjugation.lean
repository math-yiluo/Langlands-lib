import Langlands.Stabilization.Geometric.Descent.NormalizedRows
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit

/-! # Rational conjugation and projection of raw unipotent coefficients -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r t

namespace Langlands.Stabilization.Geometric.Descent

attribute [local instance] GeometricTests.partTopology

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {k : H.Indices S}
    {B : Type t} {P : D.UnipotentLifts B}

theorem RationalOrbit.admissibleΓ_of_unip (p : RationalOrbit ζ S)
    (hp : D.orbital p.orbitalClass ∈ D.Γunip) : D.admissibleΓ (D.orbital p.orbitalClass) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  have hS : S.Nonempty := ⟨_, p.arch w⟩
  change Z.IsIdentityClass (Z.domain S) (D.semisimple _).val at hp
  rw [p.semisimple_orbital D] at hp
  obtain ⟨z, hz, _⟩ := (rationalTorusFibre hS p.i p.s p.semisimpleClass p.mem_semisimpleClass).1.mp hp
  have hpol : p.polynomial = weylPolynomial (H.component p.i).reductive 1 := by
    have hc := weylPolynomial_mul_central (H.component p.i).reductive
      (z := rationalPoints.map (Z.embed p.i) z) (Z.central p.i _ z) 1
    rw [mul_one, hz] at hc
    exact hc
  have hdisc : weylDiscriminant (H.component p.i).reductive p.s = 1 :=
    (congrArg Polynomial.trailingCoeff hpol).trans (weylDiscriminant_one _)
  apply (p.admissibleΓ_iff_unit D).mpr
  intro _ v _
  rw [hdisc, map_one]

/-- The projection formula on admissible elliptic indices and the two support conditions. -/
structure RowProjection [Fintype B] (P : D.UnipotentLifts B)
    (C : CoefficientFamilies.{u,v,w,r} D) (a : B → ℂ) (k : H.Indices S) : Prop where
  inputs : C.EllipticInputs
  elliptic : ∀ b, a b ≠ 0 → (H.component (P.rep b).i).Elliptic (P.rep b).s
  projects : ∀ e : ↥(D.ΓunipAt k), e.val ∈ D.Γell → D.admissibleΓ e.val → P.ProjectsAt C a e.val

variable {C : CoefficientFamilies.{u,v,w,r} D} {a : B → ℂ}

theorem RowProjection.all [Fintype B] (R : RowProjection P C a k) (e : ↥(D.ΓunipAt k)) :
    P.ProjectsAt C a e.val := by
  by_cases he : e.val ∈ D.Γell ∧ D.admissibleΓ e.val
  · exact R.projects e he.1 he.2
  have hz : C.aEll e.val = 0 := Classical.byContradiction fun h => he (R.inputs.1 e.val h)
  rw [P.projectsAt_iff, hz]
  symm
  apply Finset.sum_eq_zero
  intro b hb
  have h : D.orbital (P.rep b).orbitalClass = e.val := (Finset.mem_filter.mp hb).2
  have ha : a b = 0 := by
    by_contra hne
    apply he
    rw [← h]
    exact ⟨(P.rep b).mem_Γell D (R.elliptic b hne), (P.rep b).admissibleΓ_of_unip (P.unip b)⟩
  rw [ha, zero_mul]

namespace LocalDescendant

variable {q : GlobalCentralExtension G Q} {i : G.Index} {s : (G.component i).points}
    (d : LocalDescendant q (q.quotientAt S i s) k)
    (h : ConjugationCompatible (d.testValues T) (D.invariantUnipAt k))
    (N : NormalizedRows P k)

/-- Reindexing raw coefficients under rational conjugation with preservation of the
quotient measures on the normalized orbits. -/
def RowTransport (a : B → ℂ) : Prop :=
  ∀ (g : (G.component i).points) (l : localLifts q (q.quotientAt S i s)),
    l.val = G.rationalAt S i g → ∃ e : Equiv.Perm B, ∀ b,
      a (e b) = a b ∧ Nonempty (d.OrbitalTransport l (N.lift b).measure (N.lift (e b)).measure)

theorem rationalAction_rows (ht : d.RowTransport N a)
    (c : RationalComponents (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s)) :
    ∃ e : Equiv.Perm B, ∀ b,
      d.rationalAction h c (N.lift b).label = (N.lift (e b)).label ∧
      a (e b) = a b ∧ (N.lift (e b)).ratio = (N.lift b).ratio := by
  obtain ⟨g, hg⟩ := (q.toCentralExtension.componentQuotient i).projectsTo_surjective s c
  obtain ⟨l, hl, hc⟩ := q.localLift_of_projectsTo S i s g c hg
  obtain ⟨e, he⟩ := ht g l hl
  refine ⟨e, fun b => ?_⟩
  obtain ⟨ha, ⟨M⟩⟩ := he b
  have hm := M.orbitalRatio h (a := (N.lift b).label) (b := (N.lift (e b)).label)
    rfl rfl (N.lift b).normalized (N.lift (e b)).normalized
  rw [hc] at hm
  exact ⟨hm.1, ha, hm.2.symm⟩

theorem aEll_rationalAction [Fintype B] (R : RowProjection P C a k) (ht : d.RowTransport N a)
    (c : RationalComponents (Q.component (q.index i)).reductive (rationalPoints.map (q.map i) s))
    (x : ↥(D.ΓunipAt k)) : C.aEll (d.rationalAction h c x).val = C.aEll x.val := by
  obtain ⟨e, he⟩ := d.rationalAction_rows h N ht c
  rw [(N.projectsAt_iff C a _).mp (R.all (d.rationalAction h c x)),
    (N.projectsAt_iff C a _).mp (R.all x)]
  symm
  refine Finset.sum_equiv e ?_ ?_
  · intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← (he b).1, Equiv.apply_eq_iff_eq]
  · intro b _
    rw [(he b).2.1, (he b).2.2]

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
