import Langlands.Endoscopy.SimultaneousTransfer.CentralizerTransport
import Langlands.Endoscopy.SimultaneousTransfer.CycleVariation
import Langlands.Endoscopy.TwistedTransferFactor.GeometricTerms

/-! `HasRowDiagrams` asks for a geometric datum with `TransferFactor.Toral.IsTorusCorrespondence`
and a system of terms realizing the root products. Transport preserves the datum, so every target
class uses the same correspondence. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.NormData
open Langlands.GroupScheme StableRepresentatives TwistedTransferFactor

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  {N : NormData α θ} {E : Auxiliary θ φ} {p q : N.Pairs E}
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Matches over one geometric conjugacy class after projecting the auxiliary target. -/
def SameTarget (p q : N.Pairs E) : Prop :=
  geometricConjugate θ (E.project p.val.1.val) (E.project q.val.1.val)

namespace SameTarget

theorem refl (p : N.Pairs E) : SameTarget p p := ⟨1, twistedSpace_conj_one _ _⟩

theorem symm (h : SameTarget p q) : SameTarget q p := geometricConjugate.symm h

theorem trans {r : N.Pairs E} (h : SameTarget p q) (k : SameTarget q r) : SameTarget p r :=
  geometricConjugate.trans h k

variable [CharZero F]

theorem source (h : SameTarget p q) : geometricConjugate α p.val.2 q.val.2 := by
  have hr : N.Related (E.project q.val.1.val) p.val.2 := by
    obtain ⟨t, x, y, hx, hy⟩ := p.property.2.2
    obtain ⟨z, hz⟩ := h
    exact ⟨t, x, y * z, hx, by rw [TwistedSpace.conj_mul, hy, hz]⟩
  exact normClass _ _ _ _ N.chart N.weyl _ _ _ hr q.property.2.2

omit [CharZero F] in
private theorem square (A : GeometricDatum.Diagram N E p) (n : RegularModel α q.val.2)
    {e : A.model.Z ≅ n.Z} (he : A.model.Transports n e)
    {x : rationalPoints ((bc).obj G)} (hx : (rationalTwist ((bc).mapIso α)).conj x
      (baseChangeBasePoint (toAlgebraicClosure F) G p.val.2) =
      baseChangeBasePoint (toAlgebraicClosure F) G q.val.2) :
    (bc).map ((A.e ≪≫ IdentityComponent.mapIso e).hom ≫ identityComponentι n.Z ≫ n.i) ≫
      (((bc).obj G).innerIso (A.x * x)).hom = CommGroupScheme.groupHom A.j ≫ N.chart.P.inclusion := by
  have hh := he.neutral (x := x) (by
    simp only [rationalExtend_eq_baseChangeBasePoint]
    exact hx)
  rw [Iso.trans_hom, Category.assoc, Functor.map_comp, hh, innerIso_mul_hom,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    ← Functor.map_comp, A.square]

/-- Transport the two matching equations while keeping the torus parameter,
restriction and root data fixed. -/
def transport (h : SameTarget p q) (A : GeometricDatum.Diagram N E p) :
    GeometricDatum.Diagram N E q where
  t := A.t
  x := A.x * h.source.choose
  y := A.y * h.choose
  source := by rw [TwistedSpace.conj_mul, A.source, h.source.choose_spec]
  target := by rw [TwistedSpace.conj_mul, A.target, h.choose_spec]
  model := q.property.2.1.some
  T := A.T
  e := A.e ≪≫ IdentityComponent.mapIso
    (A.model.existsUnique_transport q.property.2.1.some h.source).choose
  j := A.j
  square := square A _ (A.model.existsUnique_transport _ h.source).choose_spec.1
    h.source.choose_spec
  roots := A.roots
  fieldIso := A.fieldIso
  lattice := A.lattice
  action := A.action

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M : GeometricDatum N E}

theorem realizes (h : SameTarget p q) {A : GeometricDatum.Diagram N E p} (ha : A.Realizes M) :
    (h.transport A).Realizes M := ⟨ha.roots, ha.doubled, ha.norm_eq, ha.dual_eq⟩

end SameTarget

private def reference (p : N.Pairs E) : N.Pairs E :=
  Classical.choose (show ∃ q : N.Pairs E, SameTarget q p from ⟨p, SameTarget.refl p⟩)

private theorem reference_spec (p : N.Pairs E) : SameTarget (reference p) p :=
  Classical.choose_spec (show ∃ q : N.Pairs E, SameTarget q p from ⟨p, SameTarget.refl p⟩)

private theorem reference_eq (h : SameTarget p q) : reference p = reference q := by
  have he : (fun i => SameTarget i p) = (fun i => SameTarget i q) := by
    funext i
    exact propext ⟨fun k => k.trans h, fun k => k.trans h.symm⟩
  have go (f g : N.Pairs E → Prop) (hf : ∃ x, f x) (hg : ∃ x, g x) (hfg : f = g) :
      Classical.choose hf = Classical.choose hg := by
    subst g
    rfl
  exact go (fun i => SameTarget i p) (fun i => SameTarget i q)
    ⟨p, SameTarget.refl p⟩ ⟨q, SameTarget.refl q⟩ he

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M : GeometricDatum N E}

/-- Choose diagrams and character data once per projected target class.
The splitting terms and pairings are left unchanged. -/
def rowDiagrams (X : M.Terms) : M.Terms where
  diagram p := (reference_spec p).transport (X.diagram (reference p))
  realizes p := (reference_spec p).realizes (X.realizes (reference p))
  χ p := X.χ (reference p)
  chiDatum p := X.chiDatum (reference p)
  splitting := X.splitting
  cycles := X.cycles

theorem rowDiagrams_roots (X : M.Terms) (h : SameTarget p q) :
    (rowDiagrams X).relativeTerms.data.roots p = (rowDiagrams X).relativeTerms.data.roots q :=
  congrArg X.relativeTerms.data.roots (reference_eq h)

theorem rowDiagrams_relative (X : M.Terms) (h : SameTarget p q) :
    (rowDiagrams X).relativeTerms.data.relative p q = (X.cycles p q).deltaImp := by
  rw [Bifactor.relative, rowDiagrams_roots X h, mul_inv_cancel, one_mul]
  rfl

end Langlands.Endoscopy.SimultaneousTransfer.NormData

namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LocalDuality TwistedTransferFactor
open scoped PointInstances

universe w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The root products are computed using one diagram per projected target class. -/
def LocalMatching.HasRowDiagrams {X : SourceSpace F} {Y : StableSpace F}
    (B : LocalMatching X Y) : Prop :=
  ∃ (M : GeometricDatum B.N Y.E) (T : M.Terms),
    B.A.relative.roots = (NormData.rowDiagrams T).relativeTerms.data.roots

namespace LocalFamily.RowAt
variable {Z : LocalFamily.{u,w} F} {p : Regular Z.X.α} {r b : Z.RowAt p}

theorem roots_one (h : (Z.main r.index.1).HasRowDiagrams)
    (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber r.index) : r.roots q hq = 1 := by
  obtain ⟨M, T, ht⟩ := h
  have hs : NormData.SameTarget (r.pair q hq) (r.pair p r.mem) :=
    ⟨1, twistedSpace_conj_one _ _⟩
  unfold roots
  dsimp only
  rw [ht, NormData.rowDiagrams_roots T hs, mul_inv_cancel]

local notation "m" => Z.X.D.model p
local notation "H" => TorusH1 F (AlgebraicClosure F) (RegularModel.full (m))

theorem changesBy_iff (hr : (Z.main r.index.1).HasRowDiagrams)
    (hb : (Z.main b.index.1).HasRowDiagrams)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {D : DualChange A}
    {f : H →* TorusH1 F (AlgebraicClosure F) A} :
    r.ChangesBy b D f ↔ ∀ (q : Regular Z.X.α) (hq : q.val ∈ Z.fiber b.index)
      (a : (m).ClassKernel), (m).RepresentsClass q.val a →
      D.Relates (r.cycle q ((r.same b).symm ▸ hq)) (b.cycle q hq) (f a.val) := by
  constructor
  · exact fun h q hq a ha => (h q hq a ha).2
  · intro h q hq a ha
    exact ⟨(roots_one hr q _).trans (roots_one hb q _).symm, h q hq a ha⟩

end LocalFamily.RowAt
end Langlands.Endoscopy.SimultaneousTransfer
