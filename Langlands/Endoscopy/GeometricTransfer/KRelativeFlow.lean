import Langlands.Endoscopy.GeometricTransfer.KDoubleArrow
import Langlands.Endoscopy.GeometricTransfer.KArrowSmooth

/-! # Moving the first point of a relative cycle in exponential coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
open SimultaneousTransfer
open scoped ComplexConjugate ContDiff
local notation "Γ" => GaloisSide ℝ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N M' N' : Type} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {P : Arrow M N} {Q : Arrow M' N'}

/-- Logarithmic character coordinates of a real-linear map into the Lie
algebra of the second torus. -/
structure Tangent (P : Arrow M N) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  form : N → E →L[ℝ] ℂ
  mul : ∀ m n, form (m * n) = form m + form n
  real : ∀ n u, form (P.target.τ n) u = conj (form n u)

namespace Tangent
variable (L : P.Tangent E)

def point (u : E) : N →* ℂˣ :=
  MonoidHom.mk' (fun n => Units.mk0 _ (Complex.exp_ne_zero (L.form n u))) (by
    intro m n
    apply Units.ext
    change Complex.exp (L.form (m * n) u) = Complex.exp (L.form m u) * Complex.exp (L.form n u)
    rw [L.mul, add_apply, Complex.exp_add])

theorem fixed (u : E) (g : Γ) : P.target.points g (L.point u) = L.point u := by
  rcases galois_cases g with rfl | rfl
  · rw [map_one, MulAut.one_apply]
  apply MonoidHom.ext
  intro n
  rw [P.target.points_apply]
  apply Units.ext
  change conj (Complex.exp (L.form (P.target.τ n) u)) = Complex.exp (L.form n u)
  rw [L.real, Complex.exp_conj, starRingEnd_self_apply]

def flow : P.PointFlow E where
  point := L.point
  add u v := by
    apply MonoidHom.ext
    intro n
    apply Units.ext
    change Complex.exp (L.form n (u + v)) = Complex.exp (L.form n u) * Complex.exp (L.form n v)
    rw [map_add, Complex.exp_add]
  continuous n := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact Complex.continuous_exp.comp (L.form n).continuous
  cycle u := by
    refine ⟨IsLocallyConstant.one, fun g h => ?_, fun g => ?_⟩
    · change 1 = 1 * P.geometric.act₀ g 1
      erw [map_one, one_mul]
    · change P.geometric.d 1 = (L.point u)⁻¹ * P.target.points g (L.point u)
      erw [map_one, L.fixed, inv_mul_cancel]
end Tangent

/-- Transport point variation by a square of torus complexes. -/
def PointFlow.map (F : P.PointFlow E) (S : P.Square Q) : Q.PointFlow E where
  point u := (F.point u).comp S.b
  add u v := by rw [F.add]; rfl
  continuous n := F.continuous (S.b n)
  cycle u := S.geometric.cycle (F.cycle u)

/-- Variation of the point coordinate with a fixed dual cycle. -/
structure Arc (P : Arrow M N) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  base : P.Joint
  flow : P.PointFlow E

namespace Arc
variable (A : P.Arc E)

def joint (u : E) : P.Joint :=
  ⟨A.base.x * (1, A.flow.point u), A.base.y, geometric_mul A.base.hx (A.flow.cycle u), A.base.hy⟩

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
  [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)]

theorem smooth : ContDiff ℝ ∞ (fun u => ((A.joint u).term.value : ℂ)) :=
  A.flow.smooth A.base.hx A.base.hy

theorem smooth_inverse : ContDiff ℝ ∞ (fun u => (((A.joint u).term.value)⁻¹ : ℂˣ).val) :=
  A.flow.smooth_inverse A.base.hx A.base.hy

end Arc

namespace Centres
variable (D : P.Centres) {x z : X M N} {c : Γ → Γ → M →* ℂˣ} {b : Γ → N →* ℂˣ}
  (hx : Defects (Q := P) x c b) (hz : Defects (Q := P) z c b)
  (hc : ∀ g h m, m ∈ D.source.H → c g h m = 1) (hb : ∀ g n, n ∈ D.target.H → b g n = 1)
  (L : P.Tangent E) {y : Y D.source.pairs D.target.pairs} (hy : D.double.dual.IsCycle y)

/-- Move only the first member of the pair. The dual cycle on the double
need not descend to the single complex. -/
def arc (hx : Defects (Q := P) x c b) (hz : Defects (Q := P) z c b)
    (hc : ∀ g h m, m ∈ D.source.H → c g h m = 1) (hb : ∀ g n, n ∈ D.target.H → b g n = 1)
    (L : P.Tangent E) (hy : D.double.dual.IsCycle y) : D.double.Arc E :=
  ⟨⟨D.relative x z, y, D.cycle hx hz hc hb, hy⟩, L.flow.map D.first⟩

theorem arc_geometric (u : E) : ((D.arc hx hz hc hb L hy).joint u).x =
    D.relative (x.1, x.2 * L.point u) z := by
  apply Prod.ext
  · funext g
    change (D.relative x z).1 g * 1 = (D.relative x z).1 g
    erw [mul_one]
  · change D.first.geometric.f₁ x.2 / D.second.geometric.f₁ z.2 * D.first.geometric.f₁ (L.point u) =
      D.first.geometric.f₁ (x.2 * L.point u) / D.second.geometric.f₁ z.2
    erw [map_mul, div_mul_eq_mul_div]

end Centres
end Langlands.Endoscopy.GeometricTransfer.RealPhase.Arrow
