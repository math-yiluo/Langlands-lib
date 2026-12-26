import Langlands.Stabilization.Geometric.Descent.CentralPeriod
import Langlands.Stabilization.Geometric.Descent.IdentityDescent
import Langlands.Stabilization.Geometric.Descent.DescendantHeight
import Langlands.Stabilization.Geometric.CentralProjection

/-! # Lifting tests in the central period -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Geometric.Descent.CentralPeriod

open TrivialQuotient

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {S : Finset (Place F)} {ζ : Z.Character}
    {P : CentralPeriod ζ S}

theorem height_one_iff (i : G.Index) (z : Z.Points S) :
    G.height S i (Z.embedAt S (G.indices S i) z) = 1 ↔ z ∈ normOne Z S := by
  rw [mem_normOne, ← Multiplicative.toAdd.injective.eq_iff, toAdd_one,
    (centralHeight Z).2.1 S i z]
  have hinj := ambientHeight_injective_of_central (G.component i).reductive
    Z.induced.isTorus (Z.closed i) (Z.central i)
  exact map_eq_zero_iff _ hinj

/-- Once a central translate has height zero, the entire slice of such
translates is parametrized by `Z_S^1`. -/
theorem height_slice (i : G.Index) (x : G.ComponentPoints S (G.indices S i))
    (t : Z.Points S) (ht : G.height S i (Z.embedAt S (G.indices S i) t * x) = 1)
    (w : Z.Points S) :
    G.height S i (Z.embedAt S (G.indices S i) w * x) = 1 ↔
      ∃! z : normOne Z S, w = z.val * t := by
  have h (z : Z.Points S) :
      G.height S i (Z.embedAt S (G.indices S i) (z * t) * x) = 1 ↔ z ∈ normOne Z S := by
    rw [map_mul (Z.embedAt S (G.indices S i)), mul_assoc, map_mul, ht, mul_one, height_one_iff]
  constructor
  · intro hw
    have hz := (h (w * t⁻¹)).mp (by rw [inv_mul_cancel_right]; exact hw)
    refine ⟨⟨_, hz⟩, (inv_mul_cancel_right w t).symm, fun y hy => Subtype.ext ?_⟩
    change y.val = w * t⁻¹
    rw [hy, mul_inv_cancel_right]
  · rintro ⟨z, rfl, _⟩
    exact (h z.val).mpr z.property

theorem embed_mem_domain (Y : GlobalCentralTorus G) (j : G.Indices S) (z : normOne Z S) :
    Z.embedAt S j z.val ∈ Y.domain S j := by
  have key : ∀ i (hi : G.indices S i = j),
      Z.embedAt S j z.val ∈ (hi ▸ Y.componentDomain S i : Subgroup (G.ComponentPoints S j)) := by
    rintro i rfl
    change G.height S i (Z.embedAt S (G.indices S i) z.val) ∈ Y.heightImage i
    rw [(height_one_iff i z.val).mpr z.property]
    exact (Y.heightImage i).one_mem
  exact key _ (G.onto S j).choose_spec

def shift (z : normOne Z S) {Y : GlobalCentralTorus G} (x : Y.Domain S) : Y.Domain S :=
  ⟨x.1, (⟨_, embed_mem_domain Y x.1 z⟩ : Y.domain S x.1) * x.2⟩

theorem shift_one {Y : GlobalCentralTorus G} (x : Y.Domain S) :
    shift (Z := Z) 1 x = x := by
  obtain ⟨j, x⟩ := x
  have h : (⟨_, embed_mem_domain Y j (1 : normOne Z S)⟩ : Y.domain S j) = 1 :=
    Subtype.ext (map_one (Z.embedAt S j))
  simp only [shift, h, one_mul]

attribute [local instance] localTopology topology measurable

@[instance_reducible] def normMeasurable (Z : GlobalCentralTorus G) (S : Finset (Place F)) :
    MeasurableSpace (normOne Z S) := borel _

attribute [local instance] normMeasurable

local instance localGroup (Z : GlobalCentralTorus G) (v : Place F) :
    IsTopologicalGroup (Z.LocalPoints v) := by
  let : _root_.AlgebraicGeometry.IsAffine (Z.localTorus v).Z.X.left :=
    (Z.localTorus v).induced.isAffine
  have : _root_.AlgebraicGeometry.Smooth (Z.localTorus v).Z.X.hom :=
    (Z.localTorus v).induced.isTorus.isConnectedReductive_of_fieldSplitting.smooth
  exact Langlands.AlgebraicGeometry.PointTopology.rationalPoint_isTopologicalGroup
    (AtPlace F v) (Z.localTorus v).Z.toGrp

local instance normBorel : BorelSpace (normOne Z S) := ⟨rfl⟩

/-- Haar measure upstairs, with counting measure on the diagonal subgroup
in the quotient integration formula. -/
structure LiftVolume (m : P.Volume) where
  dz : Measure (normOne Z S)
  haar : dz.IsHaarMeasure
  compatible : ∀ f : normOne Z S → ℂ, Continuous f → HasCompactSupport f →
    (∀ z : normOne Z S, Summable (fun u : P.diagonal.range => f (u.val * z))) ∧
    m.Integrates (fun z => ∑' u : P.diagonal.range, f (u.val * z)) (∫ z, f z ∂dz)

variable {m : P.Volume} (v : LiftVolume m)
    {T : GeometricTests (globalCharacter G) S} {U : GeometricTests ζ S}

/-- Correct the height of `x` by `t`, then use the trivial central datum. -/
def corrected (i : G.Index) (x : Z.domain S (G.indices S i)) (t : Z.Points S)
    (ht : G.height S i (Z.embedAt S (G.indices S i) t * x.val) = 1)
    (arch : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) : (globalTorus G).Domain S :=
  ⟨G.indices S i, Z.embedAt S (G.indices S i) t * x.val, by
    rw [(globalTorus G).domain_indices arch i]
    change G.height S i _ ∈ (globalTorus G).heightImage i
    rw [ht]
    exact Subgroup.one_mem _⟩

def slice (f : T.space) (i : G.Index) (x : Z.domain S (G.indices S i)) (t : Z.Points S)
    (ht : G.height S i (Z.embedAt S (G.indices S i) t * x.val) = 1)
    (z : normOne Z S) : ℂ :=
  f.val (shift z (corrected i x t ht P.arch)) * (ζ.onPlaces S (z.val * t) : ℂ)

private theorem shift_mul {Y : GlobalCentralTorus G} (j : G.Indices S)
    (x y : Y.domain S j) (a z : normOne Z S)
    (hy : y.val = Z.embedAt S j a.val * x.val) :
    shift z (Y := Y) ⟨j, y⟩ = shift (z * a) (Y := Y) ⟨j, x⟩ := by
  apply congrArg (fun r : Y.domain S j => (⟨j, r⟩ : Y.Domain S))
  apply Subtype.ext
  change Z.embedAt S j z.val * y.val = Z.embedAt S j (z.val * a.val) * x.val
  rw [hy, map_mul, mul_assoc]

theorem slice_mul (f : T.space) (i : G.Index) (x : Z.domain S (G.indices S i))
    (t : Z.Points S) (a z : normOne Z S)
    (ht : G.height S i (Z.embedAt S (G.indices S i) t * x.val) = 1)
    (hw : G.height S i (Z.embedAt S (G.indices S i) (a.val * t) * x.val) = 1) :
    slice (P := P) f i x (a.val * t) hw z = slice (P := P) f i x t ht (a * z) := by
  rw [mul_comm a z]
  unfold slice
  rw [Subgroup.coe_mul, mul_assoc z.val]
  refine congrArg (fun y => f.val y * _) (shift_mul (Y := globalTorus G) (G.indices S i)
    (corrected i x t ht P.arch).2 (corrected i x (a.val * t) hw P.arch).2 a z ?_)
  change Z.embedAt S (G.indices S i) (a.val * t) * x.val =
    Z.embedAt S (G.indices S i) a.val * (Z.embedAt S (G.indices S i) t * x.val)
  rw [map_mul, mul_assoc]

theorem change_correction (f : T.space) (i : G.Index) (x : Z.domain S (G.indices S i))
    (t w : Z.Points S) (ht : G.height S i (Z.embedAt S (G.indices S i) t * x.val) = 1)
    (hw : G.height S i (Z.embedAt S (G.indices S i) w * x.val) = 1) :
    (∫ z, slice (P := P) f i x w hw z ∂v.dz) =
      ∫ z, slice (P := P) f i x t ht z ∂v.dz := by
  obtain ⟨a, rfl, _⟩ := (height_slice i x.val t ht w).mp hw
  let := v.haar
  exact (integral_congr_ae (Filter.Eventually.of_forall
    (fun z => slice_mul (P := P) f i x t a z ht hw))).trans
      (integral_mul_left_eq_self (slice (P := P) f i x t ht) a)

/-- The integral on every height slice, including existence of a correction. -/
def Projects (f : T.space) (g : U.space) : Prop :=
  ∀ i (x : Z.domain S (G.indices S i)),
    (∃ t : Z.Points S, G.height S i (Z.embedAt S (G.indices S i) t * x.val) = 1) ∧
    ∀ (t : Z.Points S) (ht : G.height S i (Z.embedAt S (G.indices S i) t * x.val) = 1),
      let φ := slice (P := P) f i x t ht
      Integrable φ v.dz ∧ (∫ z, φ z ∂v.dz) = g.val ⟨G.indices S i, x⟩

theorem Projects.unique {v : LiftVolume m} {f : T.space} {g g' : U.space}
    (h : Projects v f g) (h' : Projects v f g') : g = g' := by
  apply Subtype.ext
  funext x
  obtain ⟨j, x⟩ := x
  obtain ⟨i, rfl⟩ := G.onto S j
  obtain ⟨t, ht⟩ := (h i x).1
  exact ((h i x).2 t ht).2.symm.trans ((h' i x).2 t ht).2

end Langlands.Stabilization.Geometric.Descent.CentralPeriod
