import Langlands.Endoscopy.SimultaneousTransfer.DomainFiltration

/-! # Lifting simultaneous families on the domain of elliptic transfer -/
noncomputable section
universe u w z
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.Grading

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Z : LocalFamily.{u,w} F} (A : Z.Grading) (R : RowLaws.{u}) (C : Z.Compatible)

/-- The source graded surjectivity required inside the domain of elliptic matches. -/
def SourceLifting : Prop :=
  ∀ n (a : ∀ p : A.AtDegree n, A.cusp p.val), ∃ x, A.sourceBelow R (n+1) x ∧
    ∀ p : A.AtDegree n, (Z.sourceLevi p.val).constant R.toDescentLaws x.val = (a p).val

/-- Stable cuspidality of the leading proper components. -/
def TargetLeading : Prop :=
  ∀ n y, A.targetBelow R (n+1) y → ∀ p : A.AtDegree n,
    ∀ i, Z.label i = some p.val → y.val i ∈ A.stableCusp i

/-- One proper cuspidal source class matches all coordinates in the fiber,
with the equations imposed only on dense open sets. -/
def GenericLifting : Prop :=
  ∀ p ∈ A.reps, ∀ y : ∀ i : {i // Z.label i = some p}, (Z.Y i.val).tests.Q,
    (∀ i : {i // Z.label i = some p},
      y i ∈ A.stableCusp i.val ∧ y i ∈ (Z.diagram R.toDescentLaws).fixed i.val) →
    ∃ a : A.cusp p, ∀ i : {i // Z.label i = some p},
      (Z.lower p i.val i.property).GenericSolution a.val (y i)

/-- Subtract the transfer of a lift of the leading tuple. -/
theorem lift_step (hs : A.SourceLifting R) (ht : A.TargetLeading R) (hl : A.GenericLifting R)
    {n : ℕ} {y : (Z.diagram R.toDescentLaws).simultaneous} (hy : A.targetBelow R (n+1) y) :
    ∃ x, A.sourceBelow R (n+1) x ∧ A.targetBelow R n (y - Z.domainTransfer R C x) := by
  have h (p : A.AtDegree n) := hl p.val p.property.1 (fun i => y.val i.val)
    (fun i => ⟨ht n y hy p i.val i.property, y.property.1 i.val⟩)
  choose a ha using h
  obtain ⟨x, hx, he⟩ := hs n a
  refine ⟨x, hx, fun p i hi hn => ?_⟩
  change y.val i - (Z.domainTransfer R C x).val i = 0
  apply sub_eq_zero.mpr
  rcases Nat.lt_or_eq_of_le hn with hlt | heq
  · exact (hy p i hi hlt).trans (A.targetBelow_of_sourceBelow R C hx p i hi hlt).symm
  let q : A.AtDegree n := ⟨p, A.representative p i hi, heq.symm⟩
  have hg := Z.simultaneous_generic R C (t := Z.domainTransfer R C x)
    (Z.domainTransfer_solves R C x) p i hi
  have hp : (Z.sourceLevi p).constant R.toDescentLaws x.val = (a q).val := he q
  rw [hp] at hg
  exact (ha q ⟨i, hi⟩).unique R.locallyConstant hg

variable {Ω : Type z} [TopologicalSpace Ω]
  {π : (Z.diagram R.toDescentLaws).Regular (Z.rows R.toDescentLaws) → Option Ω}

theorem lift_cuspidal (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π)
    {y : (Z.diagram R.toDescentLaws).simultaneous} (hy : A.targetBelow R 0 y) :
    ∃ x, A.sourceBelow R 0 x ∧ Z.domainTransfer R C x = y := by
  let D := Z.diagram R.toDescentLaws
  have hc : D.projection y ∈ D.cuspidalTarget := by
    intro e _
    refine ⟨⟨(Submodule.mem_iInf _).mpr ?_, (Submodule.mem_iInf _).mpr ?_⟩, y.property.1 (Z.top e)⟩
    · intro r
      obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp (Z.proper e r)
      exact LinearMap.mem_ker.mpr ((y.property.2.1 e r).trans (hy p _ hp (Nat.zero_le _)))
    · exact fun r => LinearMap.mem_ker.mpr (y.property.2.2 e r)
  obtain ⟨x, hx, he⟩ := (show D.projection y ∈ (Z.domainCusp R).map (Z.domainProjection R C)
    from (Z.domainCusp_image R C h).symm ▸ hc)
  refine ⟨x, fun p _ => ?_, projectionInjective _ (Z.covers _) he⟩
  exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp (Submodule.mem_comap.mp hx) p)

/-- Each filtered target step is covered by the corresponding source step. -/
theorem lift_below (hs : A.SourceLifting R) (ht : A.TargetLeading R) (hl : A.GenericLifting R)
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π)
    {n : ℕ} {y : (Z.diagram R.toDescentLaws).simultaneous} (hy : A.targetBelow R n y) :
    ∃ x, A.sourceBelow R n x ∧ Z.domainTransfer R C x = y := by
  induction n generalizing y with
  | zero => exact A.lift_cuspidal R C h hy
  | succ n ih =>
    obtain ⟨x, hx, he⟩ := A.lift_step R C hs ht hl hy
    obtain ⟨v, hv, hvy⟩ := ih he
    refine ⟨v + x, fun p hp => ?_, by rw [map_add, hvy, sub_add_cancel]⟩
    change (Z.sourceLevi p).constant R.toDescentLaws (v.val + x.val) = 0
    rw [map_add, hv p (Nat.le_of_succ_le hp), hx p hp, add_zero]

theorem domainTransfer_surjective (hs : A.SourceLifting R) (ht : A.TargetLeading R)
    (hl : A.GenericLifting R)
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π) :
    Function.Surjective (Z.domainTransfer R C) := by
  intro y
  obtain ⟨N, hN⟩ := A.bounded
  have hb : A.targetBelow R N y := fun p _ _ hp => False.elim ((hN p).not_ge hp)
  obtain ⟨x, _, he⟩ := A.lift_below R C hs ht hl h hb
  exact ⟨x, he⟩

/-- Simultaneous transfer as a linear equivalence on the domain of elliptic matches. -/
def domainEquiv (sep : A.SourceSeparation R) (hd : A.GenericDetection)
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws))
    (hs : A.SourceLifting R) (ht : A.TargetLeading R) (hl : A.GenericLifting R)
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π) :
    Z.transferDomain ≃ₗ[ℂ] (Z.diagram R.toDescentLaws).simultaneous :=
  LinearEquiv.ofBijective (Z.domainTransfer R C)
    ⟨fun _ _ he => A.domainProjection_injective R C sep hd inv
      (congrArg (Z.diagram R.toDescentLaws).projection he), A.domainTransfer_surjective R C hs ht hl h⟩

theorem domainEquiv_apply (sep : A.SourceSeparation R) (hd : A.GenericDetection)
    (inv : (Z.diagram R.toDescentLaws).EllipticInversion (Z.rows R.toDescentLaws))
    (hs : A.SourceLifting R) (ht : A.TargetLeading R) (hl : A.GenericLifting R)
    (h : (Z.diagram R.toDescentLaws).LocalComparison (Z.rows R.toDescentLaws) π)
    (x : Z.transferDomain) :
    A.domainEquiv R C sep hd inv hs ht hl h x = Z.domainTransfer R C x := rfl

end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily.Grading
