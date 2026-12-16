import Langlands.Endoscopy.ECR.StableSeries
import Mathlib.LinearAlgebra.Projection

/-! # Ordinary and twisted distributions on the same series -/

noncomputable section
namespace Langlands.Endoscopy.ECR.TwistedExtension
open MeasureTheory BaseChange HarmonicAnalysis
universe u v
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {θ : MulAut G} {ρ : Representation ℂ G V} {T : TwistedExtension θ ρ}

namespace Exchange

private theorem commutes {S U : Subrepresentation ρ} (h : IsCompl S.toSubmodule U.toSubmodule)
    (g : G) : S.toSubmodule.projection U.toSubmodule h ∘ₗ ρ g =
      ρ g ∘ₗ S.toSubmodule.projection U.toSubmodule h := by
  apply LinearMap.ext
  intro v
  obtain ⟨x,y,rfl,_⟩ := Submodule.existsUnique_add_of_isCompl h v
  simp only [LinearMap.comp_apply, map_add, Submodule.projection_apply_left,
    Submodule.projection_apply_right, map_zero, add_zero,
    Submodule.projection_apply_of_mem_left h (S.apply_mem_toSubmodule g x.property),
    Submodule.projection_apply_of_mem_right h (U.apply_mem_toSubmodule g y.property)]

/-- The quotient projection onto the second summand along the first. -/
def projection (E : T.Exchange) : ρ.IntertwiningMap E.right.toRepresentation :=
  ⟨E.right.toSubmodule.projectionOnto E.left.toSubmodule E.compl.symm,fun g =>
    LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun (commutes E.compl.symm g) v)⟩

private theorem off {S U : Subrepresentation ρ} (h : IsCompl S.toSubmodule U.toSubmodule)
    (he : ∀ x ∈ S, T.op x ∈ U) :
    let e := S.toSubmodule.projection U.toSubmodule h
    e ∘ₗ T.op.toLinearMap ∘ₗ e = 0 := by
  exact LinearMap.ext fun v => Submodule.projection_apply_of_mem_right h
    (he _ (Submodule.projection_apply_mem h v))

end Exchange

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

/-- The two exchanged summands contribute zero even when they are isomorphic. -/
theorem Exchange.vanishes (E : T.Exchange) (ha : IsAdmissible ρ) :
    twistedDistribution μ ρ ha T.op.toLinearMap = 0 := by
  let e : Fin 2 → Module.End ℂ V := ![E.left.toSubmodule.projection E.right.toSubmodule E.compl,
    E.right.toSubmodule.projection E.left.toSubmodule E.compl.symm]
  apply twistedDistribution_eq_zero_of_offDiagonal μ ρ ha e
  · rw [Fin.sum_univ_two]
    exact Submodule.projection_add_projection_eq_id E.compl
  · intro i
    fin_cases i
    · exact Submodule.isIdempotentElem_projection E.compl
    · exact Submodule.isIdempotentElem_projection E.compl.symm
  · intro i g
    fin_cases i
    · exact commutes E.compl g
    · exact commutes E.compl.symm g
  · intro i
    fin_cases i
    · exact off E.compl E.forward
    · exact off E.compl.symm E.backward

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
theorem sub_adm (h : IsAdmissible ρ) (S : Subrepresentation ρ) :
    IsAdmissible S.toRepresentation :=
  isAdmissible_of_injective (ρ := S.toRepresentation) (σ := ρ)
    ⟨S.toSubmodule.subtype, fun _ => rfl⟩ Subtype.val_injective h

/-- Both summands contribute to the ordinary character. -/
theorem Exchange.ordinary (E : T.Exchange) (ha : IsAdmissible ρ) :
    Character.distribution μ ρ ha =
      Character.distribution μ _ (sub_adm ha E.left) +
      Character.distribution μ _ (sub_adm ha E.right) := by
  let j : E.left.toRepresentation.IntertwiningMap ρ := ⟨E.left.toSubmodule.subtype,fun _ => rfl⟩
  have hex : LinearMap.range j.toLinearMap = LinearMap.ker E.projection.toLinearMap := by
    change LinearMap.range E.left.toSubmodule.subtype = _
    rw [Submodule.range_subtype]
    exact SetLike.ext fun _ => (Submodule.projectionOnto_apply_eq_zero_iff E.compl.symm).symm
  simp only [← twistedDistribution_one]
  exact twistedDistribution_shortExact μ _ _ _ j E.projection Subtype.val_injective
    (Submodule.projectionOnto_surjective E.compl.symm) hex 1 1 1 rfl rfl

private theorem zero_space (h : IsAdmissible ρ) (hz : Subsingleton V) (d : Module.End ℂ V) :
    twistedDistribution μ ρ h d = 0 := by
  rw [show d = 0 from LinearMap.ext fun _ => hz.elim _ _,
    ← zero_smul ℂ (0 : Module.End ℂ V), twistedDistribution_smul, zero_smul]

variable {B : SmoothRep.{0,u,v} ℂ G} {A : TwistedExtension θ B.representation}
    {f : List (Fixed.{u,v} θ)} {p : List (Paired.{u,v} θ)}

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
private theorem exact_step (B : SmoothRep.{0,u,v} ℂ G) (S : Subrepresentation B.representation) :
    LinearMap.range (SmoothRep.hom (B.subtype S)).toLinearMap =
      LinearMap.ker (SmoothRep.hom (B.mkQ S)).toLinearMap := by
  change LinearMap.range S.toSubmodule.subtype = LinearMap.ker S.toSubmodule.mkQ
  rw [Submodule.range_subtype,Submodule.ker_mkQ]

private theorem sum_cons {X Y : Type*} [AddCommMonoid Y] (g : X → Y) (x : X) (l : List X) :
    (∑ i : Fin (x :: l).length, g ((x :: l).get i)) =
      g x + ∑ i : Fin l.length, g (l.get i) :=
  Fin.sum_univ_succ (fun i : Fin (l.length + 1) => g ((x :: l).get i))

def Fixed.trace (x : Fixed.{u,v} θ) : Distribution G :=
  twistedDistribution μ x.rep.representation x.adm x.twist.op.toLinearMap

/-- Sum over the fixed occurrences alone, with no semisimplicity hypothesis. -/
theorem Series.twisted (s : Series B A f p) (hb : B.IsAdmissible) :
    twistedDistribution μ B.representation hb A.op.toLinearMap =
      ∑ i : Fin f.length, (f.get i).trace μ := by
  induction s with
  | nil A hz => rw [zero_space μ hb hz A.op.toLinearMap]; simp
  | @fixed B A S hs ha hi hc f p tail ih =>
    rw [twistedDistribution_shortExact μ ha hb hc (SmoothRep.hom (B.subtype S))
      (SmoothRep.hom (B.mkQ S)) (B.subtype_injective S) (B.mkQ_surjective S) (exact_step B S)
      (A.restrict S hs).op.toLinearMap _ (A.quotient S hs).op.toLinearMap rfl rfl, ih hc,
      sum_cons]
    rfl
  | @paired B A S hs ha e hc f p tail ih =>
    rw [twistedDistribution_shortExact μ ha hb hc (SmoothRep.hom (B.subtype S))
      (SmoothRep.hom (B.mkQ S)) (B.subtype_injective S) (B.mkQ_surjective S) (exact_step B S)
      (A.restrict S hs).op.toLinearMap _ (A.quotient S hs).op.toLinearMap rfl rfl,
      show twistedDistribution μ (B.subrepresentation S).representation ha
        (A.restrict S hs).op.toLinearMap = 0 from e.vanishes μ ha, zero_add, ih hc]

def Fixed.ordinary (x : Fixed.{u,v} θ) : Distribution G :=
  Character.distribution μ x.rep.representation x.adm

def Paired.ordinary (x : Paired.{u,v} θ) : Distribution G :=
  Character.distribution μ _ (sub_adm x.adm x.pair.left) +
  Character.distribution μ _ (sub_adm x.adm x.pair.right)

private theorem ordinary_step (S : Subrepresentation B.representation)
    (hb : B.IsAdmissible) (ha : (B.subrepresentation S).IsAdmissible)
    (hc : (B.quotient S).IsAdmissible) :
    Character.distribution μ B.representation hb =
      Character.distribution μ (B.subrepresentation S).representation ha +
      Character.distribution μ (B.quotient S).representation hc := by
  rw [← twistedDistribution_one μ B.representation hb,
    ← twistedDistribution_one μ (B.subrepresentation S).representation ha,
    ← twistedDistribution_one μ (B.quotient S).representation hc]
  exact twistedDistribution_shortExact μ ha hb hc (SmoothRep.hom (B.subtype S))
    (SmoothRep.hom (B.mkQ S)) (B.subtype_injective S) (B.mkQ_surjective S)
    (exact_step B S) 1 1 1 rfl rfl

/-- The same series computes all ordinary occurrences, including both
irreducible summands of each exchanged pair. -/
theorem Series.ordinary (s : Series B A f p) (hb : B.IsAdmissible) :
    Character.distribution μ B.representation hb =
      (∑ i : Fin f.length, (f.get i).ordinary μ) + ∑ j : Fin p.length, (p.get j).ordinary μ := by
  induction s with
  | @nil B A hz =>
    rw [← twistedDistribution_one μ B.representation hb, zero_space μ hb hz 1]
    simp
  | @fixed B A S hs ha hi hc f p tail ih =>
    rw [ordinary_step μ S hb ha hc, ih hc, sum_cons, add_assoc]
    rfl
  | @paired B A S hs ha e hc f p tail ih =>
    rw [ordinary_step μ S hb ha hc, ih hc, sum_cons, add_left_comm]
    exact congrArg (fun d => (∑ i : Fin f.length, (f.get i).ordinary μ) +
      (d + ∑ j : Fin p.length, (p.get j).ordinary μ)) (e.ordinary μ ha)

end Langlands.Endoscopy.ECR.TwistedExtension
