import Langlands.Ngo.Nonstandard.StableSupport
import Langlands.Ngo.Hitchin.PointedGoodOpen
import Langlands.AlgebraicGeometry.FlatCodimensionProof
import Langlands.Geometry.Perverse.SimpleSupportProof
import Langlands.Ngo.Support.SupportGeometry

/-! # Defect and support tests on a pointed chart -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj ENat

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin

attribute [local instance 30000] adicDerived

variable {U X B A : Scheme.{u}}

/-- The relation used in the support inequality on a chart over the
pointed base, evaluated at the geometric point over the parameter. -/
def pointedDefect (p : B ⟶ A) (Δ : GeometricDeltaFunction A) (r : X ⟶ B)
    (x : X) (d : ℕ) : Prop := deltaAtPoint A Δ (p (r x)) = d

variable {p : B ⟶ A} {Δ : GeometricDeltaFunction A} {V : B.Opens}
    {r : X ⟶ B} {j : U ⟶ X}

/-- The stratum through a good point cannot be deficient. Pull back the
resulting coheight bound along a flat morphism of ambient schemes. -/
theorem goodDefectBound_of_pointed [Flat r] (good : IsGoodOpen p Δ V)
    (maps : Set.range (j ≫ r).base ⊆ V) : GoodDefectBound j (pointedDefect p Δ r) := by
  rintro _ ⟨y, rfl⟩
  let x := j y
  let d := deltaAtPoint A Δ (p (r x))
  have hv : r x ∈ V := maps ⟨y, rfl⟩
  have hnd : d ∉ deficientLevels p Δ := fun h => (lt_irrefl d) ((good (r x)).mp hv d h)
  have hcod : (d : ℕ∞) ≤ schemeCodim (pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) d) :=
    le_of_not_gt hnd
  refine ⟨d, rfl, ?_⟩
  exact (hcod.trans (iInf₂_le (r x) (show r x ∈
    pointedAnisotropicDeltaStratum p (deltaAtPoint A Δ) d from rfl))).trans
    ((flatCodimension X B r).1 x)

/-- Closed upper loci imply that the defect at the generic point is
precisely the minimum on the support, also after arbitrary base change. -/
theorem minimum_pointedDefect_iff (loci : HasDeltaLoci B (fun b => deltaAtPoint A Δ (p b)))
    {Z : Set X} {x : X} (hx : IsGenericPoint x Z) {d : ℕ} :
    MinimumDefect (pointedDefect p Δ r) Z d ↔ pointedDefect p Δ r x d := by
  have hle (y : X) (hy : y ∈ Z) :
      deltaAtPoint A Δ (p (r x)) ≤ deltaAtPoint A Δ (p (r y)) := by
    have hc := ((loci.2 (deltaAtPoint A Δ (p (r x)))).1).preimage r.continuous
    exact (hx.mem_closed_set_iff hc).mp (show deltaAtPoint A Δ (p (r x)) ≤
      deltaAtPoint A Δ (p (r x)) from le_rfl) hy
  unfold MinimumDefect pointedDefect
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hmin⟩
    exact le_antisymm (hle y hy) (hmin x hx.mem _ rfl)
  · rintro rfl
    refine ⟨⟨x, hx.mem, rfl⟩, ?_⟩
    rintro y hy _ rfl
    exact hle y hy

/-- On an irreducible closed support meeting the good open, the actual
minimum exists and satisfies the lower bound on codimension. The support
may extend into the bad locus. -/
theorem pointed_minimum_of_meets [Flat r] [IsOpenImmersion j]
    (good : IsGoodOpen p Δ V) (maps : Set.range (j ≫ r).base ⊆ V)
    (loci : HasDeltaLoci B (fun b => deltaAtPoint A Δ (p b)))
    {Z : Set X} (hirr : IsIrreducible Z) (hc : IsClosed Z)
    (meets : (Z ∩ Set.range j.base).Nonempty) :
    ∃! d : ℕ, MinimumDefect (pointedDefect p Δ r) Z d ∧ (d : ℕ∞) ≤ schemeCodim Z := by
  have hx := hirr.isGenericPoint_genericPoint hc
  have hxj := (hx.mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr meets
  obtain ⟨d, hd, hle⟩ := goodDefectBound_of_pointed good maps _ hxj
  refine ⟨d, ⟨(minimum_pointedDefect_iff loci hx).mpr hd, ?_⟩, ?_⟩
  · apply le_iInf₂
    intro y hy
    exact hle.trans (Order.coheight_anti (show y ≤ hirr.genericPoint from hx.specializes hy))
  · intro e he
    exact ((minimum_pointedDefect_iff loci hx).mp he.1).symm.trans hd

variable {ℓ : ℕ} [Fact ℓ.Prime] [TopologicalSpace.NoetherianSpace X]

/-- The exterior action test only at supports that occur, using the value
of the defect on the generic point in the open. -/
def PointedFreeAction (h : HasMiddleCut ℓ X 0) (C : Db ℓ X) (d : ℕ)
    (p : B ⟶ A) (Δ : GeometricDeltaFunction A) (r : X ⟶ B) (j : U ⟶ X) : Prop :=
  ∀ (Z : Set X) (x : X), IsGenericPoint x Z → x ∈ Set.range j.base →
    (supportOccurrences ℓ h C Z).Nonempty → ∀ z : ℕ, topologicalKrullDim Z = (z : ℕ∞) →
      FreeSupportAction ℓ h C Z z d (deltaAtPoint A Δ (p (r x)))

/-- Apply generic support geometry and the exterior action on the generic
stratum to all simple subquotients meeting the open, in every degree. -/
theorem PointedFreeAction.supportGeometryMeeting [IsOpenImmersion j] [IrreducibleSpace X]
    {h : HasMiddleCut ℓ X 0} {C : Db ℓ X} {d s : ℕ} (free : PointedFreeAction h C d p Δ r j)
    (loci : HasDeltaLoci B (fun b => deltaAtPoint A Δ (p b)))
    (geom : SupportGeometryStatement.{u}) {K : Type u} [Field K] (hK : IsFiniteOrGeometric K)
    (hne : ringChar K ≠ ℓ) (a : X ⟶ Spec (.of K)) [LocallyOfFiniteType a] [QuasiCompact a]
    (hdim : topologicalKrullDim X = (s : ℕ∞)) (n : ℤ) :
    SupportGeometryMeeting ℓ h C s d (pointedDefect p Δ r) j
      ((perverseCohomology ℓ X h n).obj C) := by
  intro E T i q hi hq hT meets δ hmin
  let Z := closedSupport ℓ T.obj
  have hirr : IsIrreducible Z := (simpleSupport K hK ℓ hne X a T).2 hT
  have hx := hirr.isGenericPoint_genericPoint (show IsClosed Z from isClosed_closure)
  have hxj := (hx.mem_open_set_iff j.isOpenEmbedding.isOpen_range).mpr meets
  have heq := (minimum_pointedDefect_iff loci hx).mp hmin
  obtain ⟨z, hz, hcod, hg⟩ := geom K hK ℓ hne X a s hdim T
  refine ⟨z, hz, hcod, fun R hR he => (hg R hR he).1, ?_⟩
  have occurs : (supportOccurrences ℓ h C Z).Nonempty :=
    ⟨n, T, ⟨hT, E, i, q, hi, hq⟩, rfl⟩
  rw [← show deltaAtPoint A Δ (p (r hirr.genericPoint)) = δ from heq]
  exact free Z _ hx hxj occurs z hz

end Langlands.Ngo.Nonstandard
