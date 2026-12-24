import Langlands.Endoscopy.CoTempered.WeylChange
import Langlands.Endoscopy.CoTempered.MixedValuations

/-! # Weyl changes from untwisted Levi identifications -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General Aubert.General.GroupTransport Plancherel Mixed

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {G : Type g} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}

namespace Series.WeylChange
variable (w : Lift A.D B.D)

/-- The Iwasawa decomposition for the target works for its conjugate
with the very same compact subgroup. -/
theorem pullback_iwasawa (x : G) : ∃ p : w.pullback.P, ∃ k : K, x = (p : G) * (k : G) := by
  obtain ⟨u, t, h⟩ := B.iwasawa w.rep
  obtain ⟨v, s, j⟩ := B.iwasawa (w.rep * x)
  have mem : w.rep⁻¹ * ((v : G) * (u : G)⁻¹) * w.rep ∈ w.pullback.P := by
    rw [w.transports_pullback.parabolic]
    simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
    exact B.D.P.mul_mem v.property (B.D.P.inv_mem u.property)
  refine ⟨⟨_, mem⟩, t⁻¹ * s, ?_⟩
  apply mul_left_cancel (a := w.rep)
  rw [j]
  change (v : G) * (s : G) = w.rep * (w.rep⁻¹ * ((v : G) * (u : G)⁻¹) * w.rep *
    ((t : G)⁻¹ * (s : G)))
  rw [h]
  group

theorem pullback_projection : Continuous w.pullback.split.projection := by
  let e := Continuous.innerConjugationEquiv w.rep
  let d := subgroupEquiv e w.transports_pullback.parabolic
  have hh : w.pullback.split.projection = w.levi.symm ∘ B.D.split.projection ∘ d := by
    funext p
    change w.pullback.split.projection p = w.levi.symm (B.D.split.projection
      (subgroupEquiv e w.transports_pullback.parabolic p))
    rw [← projection_transport B.D.split w.pullback.split e w.transports_pullback.parabolic
      w.carries w.transports_pullback.radical p]
    exact (w.levi.symm_apply_apply _).symm
  rw [hh]
  exact w.levi.symm.continuous.comp (B.projection.comp d.continuous)

variable (E : (w.act A.A.representation).Equiv B.A.representation)
  (matchχ : ∀ p (m : A.D.M), (B.χ p).val (w.levi m) = (A.χ p).val m)

/-- A fixed untwisted map intertwines the entire family when the
characters agree under conjugation by the representative. -/
def ofEquiv : A.WeylChange B where
  w := w
  closed := isClosed_conjugateSubgroup w.rep⁻¹ B.closed
  projection := pullback_projection w
  iwasawa := pullback_iwasawa w
  identify p := Representation.Equiv.mk E.toLinearEquiv (by
    intro m
    apply LinearMap.ext
    intro v
    have h := matchχ p (w.levi.symm m)
    rw [w.levi.apply_symm_apply] at h
    change E.toLinearEquiv (((A.χ p).val (w.levi.symm m) : ℂ) •
      A.A.representation (w.levi.symm m) v) = ((B.χ p).val m : ℂ) • B.A.representation m (E.toLinearEquiv v)
    rw [map_smul, h]
    exact congrArg (fun y : B.A => ((A.χ p).val (w.levi.symm m) : ℂ) • y)
      (LinearMap.congr_fun (E.isIntertwining' m) v))
  fixed _ _ := rfl

theorem ofEquiv_apply (p : Parameters b k) (v : A.A) :
    (ofEquiv w E matchχ).identify p v = E v := rfl

theorem ofEquiv_rep : (ofEquiv w E matchχ).w.rep = w.rep := rfl

end Series.WeylChange

namespace Mixed.Valuations
variable [LocallyCompactSpace G]
variable {P Q : Parabolic G} (hP : IsClosed (P.P : Set G)) (hQ : IsClosed (Q.P : Set G))
  (hM : IsClosed (P.M : Set G)) (hL : IsClosed (Q.M : Set G))
  (proj : Continuous P.split.projection) (proj' : Continuous Q.split.projection)
  (compact : IsCompact (K : Set G))
  (src : ∀ g : G, ∃ p : P.P, ∃ k : K, g = (p : G) * (k : G))
  (tgt : ∀ g : G, ∃ p : Q.P, ∃ k : K, g = (p : G) * (k : G))
  (π : SmoothRep.{0,g,r} ℂ P.M) (σ : SmoothRep.{0,g,r} ℂ Q.M)
  (D : Valuations P.M b k) (D' : Valuations Q.M b k) (w : Lift P Q)
  (E : (w.act π.representation).Equiv σ.representation)
  (hq : D.q = D'.q) (orders : ∀ m, D'.H (w.levi m) = D.H m)

local notation "A₀" => D.series P hP hM proj compact src π
local notation "B₀" => D'.series Q hQ hL proj' compact tgt σ

/-- For valuation series the conjugation test reduces to an equality
of integer vectors on the Levi subgroup. -/
def change : (A₀).WeylChange B₀ :=
  Series.WeylChange.ofEquiv (A := A₀) (B := B₀) w E (by
    let := hM.locallyCompactSpace
    let := hL.locallyCompactSpace
    intro p m
    apply Units.ext
    change ((D'.twist p).val (w.levi m) : ℂ) = ((D.twist p).val m : ℂ)
    rw [twist_val, twist_val, hq, orders])

local notation "C₀" => change hP hQ hM hL proj proj' compact src tgt π σ D D' w E hq orders

theorem change_apply (p : Parameters b k) (v : π) : (C₀).identify p v = E v := rfl

theorem change_lift : (C₀).w = w := rfl

theorem change_parabolic (x : G) :
    x ∈ (C₀).w.pullback.P ↔ w.rep * x * w.rep⁻¹ ∈ Q.P :=
  w.transports_pullback.parabolic x

theorem change_radical (x : G) :
    x ∈ (C₀).w.pullback.N ↔ w.rep * x * w.rep⁻¹ ∈ Q.N :=
  w.transports_pullback.radical x

end Mixed.Valuations
end Langlands.Endoscopy.CoTempered.MainDiagram
