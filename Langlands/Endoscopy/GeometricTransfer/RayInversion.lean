import Langlands.Endoscopy.GeometricTransfer.ArchRay

/-! # Local injectivity from regular inversion in chamber directions -/

noncomputable section
open Filter Asymptotics
open scoped Topology ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Ray
open SimultaneousTransfer

universe u v w t
variable {A : ArchOrbital.{u,v,w}} {E : Type t} {B : E → ArchOrbital.{u,v,w}} (S : Set A.X)
  (U : ∀ e, Set (B e).X) (L : ∀ e, A.Q →L[ℂ] (B e).Q) (R : A.Ray)

/-- One row of a bounded inverse transfer formula on regular points. The
same elliptic datum may occur several times, with different directions. -/
structure Inversion where
  Row : Type
  [finite : Fintype Row]
  datum : Row → E
  target : ∀ j, (B (datum j)).Ray
  over : ∀ j, (target j).Over (U (datum j))
  weight : Row → ℝ → ℂ
  bound : ∀ j, weight j =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ)
  formula : ∀ x, ∀ᶠ t in 𝓝[>] (0 : ℝ), A.tests.eval (R.point t) x =
    ∑ j, weight j t * (B (datum j)).tests.eval ((target j).point t) (L (datum j) x)

attribute [instance] Inversion.finite

/-- Construct the inverse formula from forward matching on a finite block.
Only the source column `i` needs a smooth expansion. -/
def ofBlock {I J : Type} [Fintype I] [Fintype J]
    (i : I) (p : I → ℝ → A.tests.Index) (hp : R.point =ᶠ[𝓝[>] (0 : ℝ)] p i)
    (e : J → E) (q : ∀ j, (B (e j)).Ray) (ho : ∀ j, (q j).Over (U (e j)))
    (M : ℝ → FiniteBlock I J)
    (hb : ∀ j, (fun t => (M t).inverseCoeff i j) =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ))
    (he : ∀ x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (M t).forward (fun k => A.tests.eval (p k t) x) =
        fun j => (B (e j)).tests.eval ((q j).point t) (L (e j) x)) :
    Inversion U L R where
  Row := J
  datum := e
  target := q
  over := ho
  weight j t := (M t).inverseCoeff i j
  bound := hb
  formula x := by
    filter_upwards [hp, he x] with t ht ht'
    have h := (M t).left (fun k => A.tests.eval (p k t) x)
    rw [ht'] at h
    rw [ht]
    exact congrFun h.symm i

variable {U L R}

theorem Inversion.flat (M : Inversion U L R) (x : A.Q)
    (hx : ∀ e, (B e).localize (U e) (L e x) = 0) :
    ∀ n, RayJet.coeff (R.extend x) n = 0 := by
  refine RayJet.recover (R.smooth x) (fun j => (M.target j).smooth (L (M.datum j) x))
    M.weight M.bound ?_ (fun j => (M.target j).flat (M.over j) (hx _))
  have he := Filter.eventually_all.mpr fun j => (M.target j).evaluates (L (M.datum j) x)
  filter_upwards [R.evaluates x, M.formula x, he] with t ht hf hg
  rw [ht, hf]
  exact Finset.sum_congr rfl fun j _ => congrArg (M.weight j t * ·) (hg j).symm

variable (U L)

/-- A family of regular directions that separates the source localization
and admits regular inversion over the chosen target supports. -/
structure Directions where
  D : Type
  ray : D → A.Ray
  over : ∀ d, (ray d).Over S
  separates : Function.Injective (coordinates ray over)
  inverse : ∀ d, Inversion U L (ray d)

variable {S U L}

theorem Directions.zero (P : Directions S U L) (x : A.Q)
    (hx : ∀ e, (B e).localize (U e) (L e x) = 0) : A.localize S x = 0 := by
  apply P.separates
  rw [map_zero]
  funext p
  exact (P.inverse p.1).flat x hx p.2

theorem Directions.injective (P : Directions S U L)
    (T : A.Local S →L[ℂ] (∀ e, (B e).Local (U e)))
    (comm : ∀ x e, T (A.localize S x) e = (B e).localize (U e) (L e x)) :
    Function.Injective T := by
  refine (injective_iff_map_eq_zero T).mpr ?_
  intro z hz
  obtain ⟨x, hx⟩ := (A.germKernel S).mkQ_surjective z
  change A.localize S x = z at hx
  rw [← hx] at hz ⊢
  exact P.zero x fun e => (comm x e).symm.trans (congrFun hz e)

end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Ray
