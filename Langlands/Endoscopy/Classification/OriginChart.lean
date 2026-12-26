import Langlands.Endoscopy.Classification.IdentityExpansion
import Langlands.Endoscopy.Classification.ResidualDescent
import Langlands.Endoscopy.Classification.ResidualConstantTerm

/-! # The ordinary trace at the Arthur element in product coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.ProperInduction
open MeasureTheory HarmonicAnalysis SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
universe u v w i g r o

private theorem trace_partial {G H : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [TotallyDisconnectedSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    (f : SchwartzBruhat (G × H))
    {V Z : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H Z) (hρ : IsAdmissible ρ)
    (hσ : IsAdmissible σ) (ha : IsAdmissible (Langlands.Induction.BinaryTensor.external ρ σ)) :
    Character.distribution (μ.prod ν) (Langlands.Induction.BinaryTensor.external ρ σ) ha f =
      Character.distribution ν σ hσ (Distribution.partialApplyFst (Character.distribution μ ρ hρ) f) := by
  obtain ⟨n, a, b, hf⟩ := SchwartzBruhat.exists_tensor_expansion f
  have he : f = ∑ j, SchwartzBruhat.tensor (a j) (b j) := by
    ext ⟨x,y⟩
    simpa using hf x y
  refine (Generic.externalTrace μ ν f a b (fun y => hf y.1 y.2) ρ σ hρ hσ ha).trans ?_
  rw [he]
  simp only [map_sum, Distribution.partialApplyFst_tensor, map_smul, smul_eq_mul]

private theorem trace_descend {L H : LocalGroup.{g}} [NonarchimedeanGroup L.X]
    [SecondCountableTopology L.X] [SecondCountableTopology H.X]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {Q : ParabolicModel L.X (G × H.X)}
    (D : Q.Coordinates (μ.prod H.haar))
    {V Z : Type (max g r)} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    (ρ : Representation ℂ G V) (σ : Representation ℂ H.X Z) (hρ : IsAdmissible ρ)
    (hσ : IsAdmissible σ) (ha : IsAdmissible (Langlands.Induction.BinaryTensor.external ρ σ))
    (f : SchwartzBruhat L.X) :
    Character.distribution (μ.prod H.haar) (Langlands.Induction.BinaryTensor.external ρ σ) ha
      (D.constant f) =
      Character.distribution H.haar σ hσ (D.descend (Character.distribution μ ρ hρ) f) :=
  trace_partial μ H.haar (D.constant f) ρ σ hρ hσ ha

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    (p : B.ProperInduction x) (T : B.GeneralLinear)
    (P : ParabolicModel (B.group x).X (p.Levi T))
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [SecondCountableTopology (B.group p.residual).X]
    [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]

/-- Coordinates for descent by the actual inducing character. -/
structure OriginChart where
  dg : Measure (p.GLProduct T)
  [haar : dg.IsHaarMeasure]
  coords : P.Coordinates (dg.prod (B.group p.residual).haar)
  components : coords.Components

namespace OriginChart

private theorem of_sum (H : LocalGroup.{g}) {I J : Type o} [Fintype I] [Fintype J]
    {V : I → Type r} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ H.X (V i)) (ha : ∀ i, IsAdmissible (ρ i))
    (label : J → H.Irr.{g,r})
    (hi : H.identity.toSubgroup.index = 1 ∨ H.identity.toSubgroup.index = 2)
    (he : ∀ f : H.IdentityTest, ∑ i, Character.distribution H.haar (ρ i) (ha i) f.val =
      ∑ j, H.theta (label j) f.val) :
    (∀ i, IsFiniteLength (MonoidAlgebra ℂ H.X) (ρ i).asModule) ∧
    ((∀ i, IsUnitarizable (ρ i)) → ∀ j, H.Unitary (label j)) := by
  let A := fun i => SmoothRep.of (ρ i) (ha i).1
  have e : H.IdentityExpansion A ha label := he
  exact ⟨e.length hi, e.unitary hi⟩

variable {p T P} (C : p.OriginChart T P)
attribute [local instance] haar

/-- The constant term evaluated against the GL character in its first variable. -/
def residual (f : (B.group x).IdentityTest) : (B.group p.residual).IdentityTest :=
  let θ := Character.distribution C.dg (p.glModel T) (p.glModel_admissible T)
  ⟨C.coords.descend θ f.val, fun z hz => C.coords.descend_zero C.components θ f.val z
    fun y hy => f.property y (mt hy.mp hz)⟩

/-- A comparison of two normalized distributions at the Arthur elements. -/
def Comparison : Prop := ∀ f, B.arthurTrace x f = B.arthurTrace p.residual (C.residual f)

private theorem constant_trace (c : p.Class) (f : (B.group x).IdentityTest) :
    Character.distribution (C.dg.prod (B.group p.residual).haar)
      (p.inducing T c) (p.inducing_admissible T c) (C.coords.constant f.val) =
      (B.group p.residual).theta c.val (C.residual f).val := by
  have e := trace_descend.{g,r} (L := B.group x) (H := B.group p.residual) (G := p.GLProduct T)
    (Q := P) C.dg C.coords (p.glModel T) ((B.group p.residual).model c.val).representation
    (p.glModel_admissible T) c.val.property (p.inducing_admissible T c) f.val
  unfold inducing
  refine e.trans ?_
  rfl

theorem trace (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (c : p.Class) (ha : IsAdmissible (p.ind T P c)) (f : (B.group x).IdentityTest) :
    Character.distribution (B.group x).haar (p.ind T P c) ha f.val =
      (B.group p.residual).theta c.val (C.residual f).val := by
  have h := C.coords.trace (ρ := p.inducing T c) ord (p.inducing_admissible T c) f.val
  unfold ind at ha ⊢
  have e := h ha
  exact e.trans (C.constant_trace c f)

variable {C}

/-- Count every residual occurrence. The two group kinds agree, so the
normalizing factors cancel even in the orthogonal case. -/
theorem Comparison.induction (h : C.Comparison)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) :
    (∀ c : p.Class, IsFiniteLength (MonoidAlgebra ℂ (B.group x).X) (p.ind T P c).asModule) ∧
    ((∀ c : p.Class, IsUnitarizable (p.ind T P c)) → B.UnitaryMembers x) := by
  let s := (B.packet p.residual).toSupport
  have hi : (B.group x).identity.toSubgroup.index = 1 ∨
      (B.group x).identity.toSubgroup.index = 2 := by
    have he := B.components (B.P x).group (by rw [B.group_eq]; exact lt_of_le_of_lt (Nat.zero_le _) p.smaller)
    rw [he]
    cases B.C.kind (B.P x).group <;> simp [ECR.Kind.index]
  have ha := p.ind_admissible T P C.coords.compact
  have eq (f : (B.group x).IdentityTest) :
      (∑ j, Character.distribution (B.group x).haar (p.ind T P (s j)) (ha (s j)) f.val) =
        ∑ j, (B.group x).theta ((B.packet x).label j) f.val := by
    have e := congrFun (B.index_smul_arthurTrace p.residual) (C.residual f)
    rw [p.residual_kind, Pi.smul_apply, ← h] at e
    exact (Finset.sum_congr rfl fun j _ => C.trace ord (s j) (ha (s j)) f).trans
      (e.symm.trans (congrFun (B.index_smul_arthurTrace x) f))
  have result := of_sum (B.group x) (fun j => p.ind T P (s j)) (fun j => ha (s j))
    (B.packet x).label hi eq
  refine ⟨?_, fun hu => result.2 fun j => hu (s j)⟩
  rintro ⟨π,j,rfl⟩
  exact result.1 j

end OriginChart
end Langlands.Endoscopy.Classification.PacketTable.ProperInduction
