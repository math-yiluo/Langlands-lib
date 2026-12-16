import Langlands.Endoscopy.Real.RealEllipticSignatureStatement
import Langlands.Endoscopy.Real.RealEllipticLabelStatement

/-! # Conjugacy of ordered elliptic rotations over the reals -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes

namespace EllipticPlanes.Chart

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m} (e : Chart d s) (f : Chart d t)

/-- The torus is marked, so the parameter on both sides is the same. -/
def Intertwines (g : full m d) : Prop :=
  ∀ u : CompactElliptic m, g * e.rotate u = f.rotate u * g

/-- Relative determinant of two systems of coordinates on the same space. -/
def orientation : ℝˣ := LinearEquiv.det (e.coord.trans f.coord.symm)

/-- Transport equal signed coordinates from the first chart to the second. -/
def transport (h : s = t) : full m d :=
  ⟨e.coord.trans f.coord.symm, by
    intro x y
    change pairing m d (f.coord.symm (e.coord x)) (f.coord.symm (e.coord y)) = pairing m d x y
    rw [← f.isometry, f.coord.apply_symm_apply, f.coord.apply_symm_apply, ← h, e.isometry]⟩

theorem transport_apply (h : s = t) (x : Space m ℝ) :
    f.coord ((e.transport f h).val x) = e.coord x := f.coord.apply_symm_apply _

theorem transport_det (h : s = t) : det m d (e.transport f h) = e.orientation f := rfl

theorem transport_intertwines (h : s = t) : e.Intertwines f (e.transport f h) := by
  intro u
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply f.coord.injective
  funext i
  change f.coord ((e.transport f h).val ((e.rotate u).val x)) i =
    f.coord ((f.rotate u).val ((e.transport f h).val x)) i
  rw [transport_apply, e.rotate_apply, f.rotate_apply, transport_apply]

/-- Act on a marked embedding by an ambient real isometry. -/
def conjugate (g : full m d) : Chart d s where
  coord := g.val.symm.trans e.coord
  isometry x y := (e.isometry _ _).trans ((g⁻¹).property x y)

theorem conjugate_transport (g : full m d) : e.transport (e.conjugate g) rfl = g := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change g.val (e.coord.symm (e.coord x)) = _
  rw [e.coord.symm_apply_apply]

theorem conjugate_intertwines (g : full m d) : e.Intertwines (e.conjugate g) g := by
  simpa only [conjugate_transport] using e.transport_intertwines (e.conjugate g) rfl

theorem Intertwines.inv_mul {g k : full m d} (hg : e.Intertwines f g)
    (hk : e.Intertwines f k) : e.Intertwines e (g⁻¹ * k) := by
  intro u
  rw [mul_assoc, hk, ← mul_assoc, inv_mul_eq_iff_eq_mul.mpr (show f.rotate u =
    g * (e.rotate u * g⁻¹) by rw [← mul_assoc, hg, mul_inv_cancel_right]), mul_assoc]

theorem Intertwines.mul {r : PairSigns m} {a : Chart d r} {g k : full m d}
    (hg : e.Intertwines f g) (hk : a.Intertwines e k) : a.Intertwines f (g * k) := by
  intro u
  rw [mul_assoc, hk, ← mul_assoc, hg, mul_assoc]

end EllipticPlanes.Chart

/-- Any pointwise intertwiner of the two ordered actions has the same signs on source
and target, and is given by a unique tuple of phases between their coordinates. -/
def RealEllipticEmbeddingStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s t : PairSigns m) (e : Chart d s) (f : Chart d t) (g : full m d),
    e.Intertwines f g → s = t ∧ ∃! u : CompactElliptic m,
      ∀ (x : Space m ℝ) (i : Half m), f.coord (g.val x) i = (u i : ℂ) * e.coord x i

namespace RealEllipticEmbeddingStatement

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m} (h : RealEllipticEmbeddingStatement)
    (e : Chart d s) (f : Chart d t)

include h

theorem centralizer (g : full m d) : e.Intertwines e g ↔ g ∈ e.rotate.range := by
  constructor
  · intro hg
    obtain ⟨u, hu, _⟩ := (h m d s s e e g hg).2
    refine ⟨u, Subtype.ext (LinearEquiv.ext fun x => e.coord.injective ?_)⟩
    funext i
    exact (e.rotate_apply u x i).trans (hu x i).symm
  · rintro ⟨u, rfl⟩ v
    rw [← map_mul, ← map_mul, mul_comm u v]

theorem full_conjugacy : (∃ g : full m d, e.Intertwines f g) ↔ s = t :=
  ⟨fun ⟨g, hg⟩ => (h m d s t e f g hg).1,
    fun he => ⟨_, e.transport_intertwines f he⟩⟩

theorem det_intertwiner {g : full m d} (hg : e.Intertwines f g) :
    det m d g = e.orientation f := by
  have he := (h m d s t e f g hg).1
  have hc := Chart.Intertwines.inv_mul e f (e.transport_intertwines f he) hg
  obtain ⟨u, hu⟩ := (h.centralizer e _).mp hc
  have hs : det m d ((e.transport f he)⁻¹ * g) = 1 := hu ▸ e.rotate_special u
  rw [map_mul, map_inv, Chart.transport_det] at hs
  exact (inv_mul_eq_one.mp hs).symm

theorem special_conjugacy : (∃ g : special m d, e.Intertwines f g.val) ↔
    s = t ∧ e.orientation f = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨(h.full_conjugacy e f).mp ⟨_, hg⟩, (h.det_intertwiner e f hg).symm.trans g.property⟩
  · rintro ⟨he, ho⟩
    exact ⟨⟨e.transport f he, ho⟩, e.transport_intertwines f he⟩

theorem opposite : ¬ ∃ g : special m d, e.Intertwines (e.conjugate (epsilon m d)) g.val := by
  rw [h.special_conjugacy, ← Chart.transport_det e _ rfl, Chart.conjugate_transport, det_epsilon]
  intro he
  have he' : (-1 : ℝ) = 1 := congrArg Units.val he.2
  norm_num at he'

omit h in
theorem representatives (he : s = t) :
    (∃ g : special m d, e.Intertwines f g.val) ∨
    (∃ g : special m d, (e.conjugate (epsilon m d)).Intertwines f g.val) := by
  by_cases hg : e.transport f he ∈ special m d
  · exact Or.inl ⟨⟨_, hg⟩, e.transport_intertwines f he⟩
  obtain ⟨g, hg'⟩ := (det_neg_one_iff _).mp ((notMem_special_iff _).mp hg)
  right
  refine ⟨g, fun u => mul_right_cancel (b := epsilon m d) ?_⟩
  have hu := e.transport_intertwines f he u
  rw [hg'] at hu
  rw [mul_assoc, ← e.conjugate_intertwines (epsilon m d) u, ← mul_assoc, hu, mul_assoc]

theorem relative_label (base : PairSigns m) :
    signLabel m (s / base) = signLabel m (t / base) ↔ ∃ g : full m d, e.Intertwines f g := by
  rw [h.full_conjugacy, (signLabel_injective m).eq_iff, div_left_inj]

end RealEllipticEmbeddingStatement

end Langlands.Endoscopy.Real
