import Langlands.Endoscopy.CoTempered.CompactTests
import Langlands.Endoscopy.CoTempered.OneBlock
import Langlands.Representation.Plancherel.UnramifiedCharacterTransport

/-! # The Weyl-translated compact picture and the two Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Langlands.Endoscopy.Classification Plancherel

universe g r t
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}

namespace Series
variable {S : Type t} (Y : Series.{g,r,t} S K)

/-- Transport both the underlying Levi representation and its unramified
twists along the representative, keeping the original compact subgroup. -/
def along {E : Parabolic G} (w : Lift Y.D E) (closed : IsClosed (E.P : Set G))
    (projection : Continuous E.split.projection)
    (iwasawa : ∀ g : G, ∃ p : E.P, ∃ k : K, g = (p : G) * (k : G)) : Series.{g,r,t} S K where
  D := E
  closed := closed
  projection := projection
  compact := Y.compact
  iwasawa := iwasawa
  A := SmoothRep.of (w.act Y.A.representation)
    (isSmooth_comp _ w.levi.symm.continuous Y.A.isSmooth)
  rank := Y.rank
  ν i := (Y.ν i).comp w.levi.symm.toMonoidHom
  continuous i := (Y.continuous i).comp w.levi.symm.continuous
  χ s := unramifiedCharactersHomeomorph w.levi Y.ν (Y.χ s)

/-- The special case preserving the Levi, with the original positive radical. -/
def translate (w : Lift Y.D Y.D) : Series.{g,r,t} S K :=
  Y.along w Y.closed Y.projection Y.iwasawa

/-- Classification coordinates with the Levi realized as a subgroup. -/
def model : ParabolicModel G Y.D.M where
  P := Y.D.P
  closed := Y.closed
  project := Y.D.split.projection
  lift := Subgroup.inclusion Y.D.split.levi_le
  section_eq := Y.D.split.projection_levi
  contProject := Y.projection
  contLift := continuous_subtype_val.subtype_mk _
  half := Y.D.half

def modelLift (w : Lift Y.D Y.D) : Y.model.Lift where
  rep := w.rep
  act := w.levi
  acts _ := rfl

variable (A : Series.{g,r,0} ℂ K) (w : Lift A.D A.D)

omit [LocallyCompactSpace G] in
theorem translate_family (s : ℂ) : (A.translate w).family s = w.act (A.family s) := rfl

set_option maxHeartbeats 900000 in
theorem exists_flat_translate (z : ℂ) (v : A.D.sections (w.act (A.family z))) :
    ∃ f, Flat A.D K.toSubgroup (fun s => w.act (A.family s)) f ∧ f z = v :=
  (A.translate w).exists_flat z v

set_option maxHeartbeats 600000 in
theorem holomorphic_translate
    (R : ∀ s, (A.induced s).act.IntertwiningMap ((A.translate w).induced s).act)
    (h : ∀ f, Flat A.D K.toSubgroup A.family f → ∀ l : Module.Dual ℂ (K → A.A),
      AnalyticAt ℂ (fun s => l (fun k : K =>
        (R s (f s)).1.1 k.val)) 0) :
    Charts.Holomorphic A.induced (A.translate w).induced (A.chart 0)
      ((A.translate w).chart 0) R :=
  (A.holomorphic_iff (A.translate w) R).mpr h

/-- Induce the Levi identification on the Weyl translate at zero. -/
def identify (e : (w.act (A.family 0)).Equiv (A.family 0)) :
    (A.D.ind (w.act (A.family 0))).Equiv (A.D.ind (A.family 0)) :=
  Induction.smoothInducedEquiv A.D.P
    (twistEquiv A.D.half.toMonoidHom (Representation.Equiv.mk e.toLinearEquiv
      (fun p => e.isIntertwining' (A.D.split.projection p))))

variable (R : (A.induced 0).act.IntertwiningMap ((A.translate w).induced 0).act)
  (e : (w.act (A.family 0)).Equiv (A.family 0))

def operator : ParabolicModel.Operator (A.family 0) (A.modelLift w) := ⟨R, e⟩

theorem identify_map : (A.identify w e).toIntertwiningMap = A.D.map e := rfl

theorem operator_generic : (A.operator w R e).selfMap = w.selfMap (A.family 0) R e := rfl

end Series
end Langlands.Endoscopy.CoTempered.MainDiagram
