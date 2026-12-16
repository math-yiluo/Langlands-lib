import Langlands.Endoscopy.Real.RealEllipticComplexificationStatement

/-! # Stable conjugacy and the Galois cocycle of a marked rotation embedding -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m}

theorem scale_mul (a b : Points m) (x : Pairs m) :
    scale (a * b) x = scale a (scale b x) := by
  funext i
  simp [scale, pairScale, mul_assoc, mul_left_comm]

theorem descent_relative (s t : PairSigns m) (x : Pairs m) :
    descent t x = scale (ellipticSigns m (t / s)) (descent s x) := by
  funext i
  change _ = pairScale (ellipticSigns m (t / s) i) (descent s x i)
  have hi : (ellipticSigns m (t / s) i)⁻¹ = ellipticSigns m (t / s) i :=
    congrFun (ellipticSigns_inv _) i
  rw [pairScale, hi]
  simp only [descent, map_div, Pi.div_apply, ← mul_assoc, ← Units.val_mul,
    div_mul_cancel]

namespace ComplexChart

variable {e : Chart d s} {f : Chart d t} (E : ComplexChart e) (F : ComplexChart f)

def Intertwines (g : full m (complexUnit d)) : Prop :=
  ∀ a : Points m, g * E.rotate a = F.rotate a * g

/-- Conjugacy by a complex determinant-one isometry, preserving the torus marking. -/
def Stable : Prop := ∃ g : special m (complexUnit d), E.Intertwines F g.val

theorem transition_intertwines : E.Intertwines F (E.transition F) := by
  intro a
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply F.coord.injective
  change F.coord ((E.transition F).val ((E.rotate a).val x)) =
    F.coord ((F.rotate a).val ((E.transition F).val x))
  rw [transition_apply, rotate_apply, rotate_apply, transition_apply]

/-- The equation identifying the torus coordinate of `g⁻¹ σ(g)`. -/
def HasCocycle (g : full m (complexUnit d)) (z : Points m) : Prop :=
  ∀ x : Space m ℂ, star (g.val x) = g.val ((E.rotate z).val (star x))

theorem cocycle_unique {g : full m (complexUnit d)} {z w : Points m}
    (hz : E.HasCocycle g z) (hw : E.HasCocycle g w) : z = w := by
  apply E.rotate_injective
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have h := g.val.injective ((hz (star x)).symm.trans (hw (star x)))
  rwa [star_star] at h

theorem transition_cocycle : E.HasCocycle (E.transition F) (ellipticSigns m (t / s)) := by
  intro x
  apply F.coord.injective
  rw [F.conjugation, transition_apply, transition_apply, rotate_apply, E.conjugation,
    descent_relative s t]

theorem rotate_conjugation (a : Points m) (x : Space m ℂ) :
    star ((E.rotate a).val x) = (E.rotate (sigma m a)).val (star x) := by
  apply E.coord.injective
  rw [E.conjugation, rotate_apply, descent_scale, rotate_apply, E.conjugation]

theorem cocycle_mul {g : full m (complexUnit d)} {z : Points m}
    (hz : E.HasCocycle g z) (a : Points m) :
    E.HasCocycle (g * E.rotate a) (z * (sigma m a / a)) := by
  intro x
  change star (g.val ((E.rotate a).val x)) =
    g.val ((E.rotate a).val ((E.rotate _).val (star x)))
  rw [hz, rotate_conjugation]
  have he : E.rotate z * E.rotate (sigma m a) = E.rotate a * E.rotate (z * (sigma m a / a)) := by
    rw [← map_mul, ← map_mul, mul_left_comm a, mul_div_cancel]
  exact congrArg g.val (congrArg (fun k : full m (complexUnit d) => k.val (star x)) he)

theorem cocycle_formula (a : Points m) : E.HasCocycle (E.transition F * E.rotate a)
    (ellipticSigns m (t / s) * (sigma m a / a)) := E.cocycle_mul (E.transition_cocycle F) a

end ComplexChart

end EllipticPlanes

/-- Intertwiners of two complexified marked embeddings form a torsor under the
source torus, with distinguished point given by the isotropic coordinates. -/
def RealEllipticStableStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s t : PairSigns m) (e : Chart d s) (f : Chart d t)
    (E : ComplexChart e) (F : ComplexChart f) (g : full m (complexUnit d)),
    E.Intertwines F g → ∃! a : Points m, g = E.transition F * E.rotate a

namespace RealEllipticStableStatement

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m} {e : Chart d s} {f : Chart d t}
    (h : RealEllipticStableStatement) (E : ComplexChart e) (F : ComplexChart f)

include h

theorem stable_iff : E.Stable F ↔ det m (complexUnit d) (E.transition F) = 1 := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, ha, _⟩ := h m d s t e f E F g.val hg
    have hd : det m (complexUnit d) g.val = 1 := g.property
    rw [ha, map_mul, show det m _ (E.rotate a) = 1 from E.rotate_special a, mul_one] at hd
    exact hd
  · exact fun hd => ⟨⟨_, hd⟩, E.transition_intertwines F⟩

theorem cocycle {g : full m (complexUnit d)} (hg : E.Intertwines F g) :
    ∃! z : Points m, E.HasCocycle g z ∧
      ∃ a : Points m, z = ellipticSigns m (t / s) * (sigma m a / a) := by
  obtain ⟨a, rfl, _⟩ := h m d s t e f E F g hg
  exact ⟨_, ⟨E.cocycle_formula F a, a, rfl⟩, fun _ hz => E.cocycle_unique hz.1 (E.cocycle_formula F a)⟩

theorem rational_iff (hr : RealEllipticEmbeddingStatement) :
    (∃ g : special m d, e.Intertwines f g.val) ↔ E.Stable F ∧ s = t := by
  rw [hr.special_conjugacy, h.stable_iff, and_comm (a := s = t)]
  by_cases he : s = t
  · have hd := E.transition_det F he
    simp only [← Units.val_inj, hd, Units.val_one, Complex.ofReal_eq_one]
  · simp [he]

theorem label_iff (hr : RealEllipticEmbeddingStatement) (hs : E.Stable F) (b : PairSigns m) :
    signLabel m (s / b) = signLabel m (t / b) ↔ ∃ g : special m d, e.Intertwines f g.val := by
  rw [h.rational_iff E F hr, eq_true hs, true_and, (signLabel_injective m).eq_iff, div_left_inj]

theorem realize (hc : RealEllipticComplexificationStatement) (f : Chart d t) :
    ∃ (f' : Chart d t) (F' : ComplexChart f'), E.Stable F' := by
  obtain ⟨F⟩ := hc m d t f
  by_cases hs : E.Stable F
  · exact ⟨f, F, hs⟩
  let f' := f.conjugate (epsilon m d)
  obtain ⟨F'⟩ := hc m d t f'
  refine ⟨f', F', (h.stable_iff E F').mpr ?_⟩
  have hd : (det m (complexUnit d) (E.transition F)).val = -1 :=
    (det_eq_one_or_neg_one _).resolve_left (fun k => hs ((h.stable_iff E F).mpr (Units.ext k)))
  have he := F.transition_det F' rfl
  rw [← Chart.transport_det f f' rfl, Chart.conjugate_transport, det_epsilon] at he
  apply Units.ext
  rw [← E.transition_mul F F', map_mul, Units.val_mul, hd, he]
  simp

theorem range (hc : RealEllipticComplexificationStatement) (hp : RealEllipticSignatureStatement)
    (t : PairSigns m) : (∃ (f : Chart d t) (F : ComplexChart f), E.Stable F) ↔
      2 * positivePlanes t = positiveIndex m d := by
  rw [← (hp m d).1 t]
  exact ⟨fun ⟨f, _⟩ => ⟨f⟩, fun ⟨f⟩ => h.realize E hc f⟩

end RealEllipticStableStatement

end Langlands.Endoscopy.Real
