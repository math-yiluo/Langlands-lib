import Langlands.Endoscopy.Weighted.SignedReferenceValue
import Langlands.Endoscopy.Weighted.ContinuousLogPlacement

/-! # Removing the auxiliary coordinates in continuous cohomology -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal RootSigns

private theorem extends_family {Γ Δ I H : Type*} [TopologicalSpace Δ] [Finite I]
    {π : Γ → Δ} {f : Γ → I → H} (h : ∀ i, ExtendsLocally π (fun g => f g i)) :
    ExtendsLocally π f := by
  refine ⟨fun δ i => (h i).lift δ, ?_, fun g => funext fun i => (h i).restrict g⟩
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun δ => ?_
  have he := Filter.eventually_all.mpr (fun i => (h i).lc.eventually_eq δ)
  exact he.mono fun _ hh => funext hh

private theorem boundary_one {Γ U V : Type*} [Group Γ] [CommGroup U] [CommGroup V]
    (X : TorusComplex Γ U V) : X.boundary 1 = 1 := by
  apply Prod.ext
  · funext g
    simp [TorusComplex.boundary]
  · exact map_one _

namespace SignedAction
variable {G Γ : Type} [Group G] [Group Γ] {I A B F U V K T W H : Type*} [CommGroup A]
  [CommGroup B] [CommGroup F] [CommGroup U] [CommGroup V] [CommGroup K] [CommGroup T]
  [CommGroup W] [CommGroup H] [Fintype I]
  {s : RootSigns G I} {a : G →* MulAut K} {Y : TorusComplex G U V}
  {w : F →* K} {L : TorusComplex G A B} {b : G →* MulAut F} {t : s.Coordinates b L}
  {r : s.Coordinates a Y} {p : L.Map Y} {e : Exponential t r p w}
  {X : TorusComplex G T W} {c : G →* MulAut H} {m : s.Coordinates c X}
  (P : SignedAction Γ s)
  {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {π : Γ →* Gal(Ω/k)}

/-- Extension tests on the index permutation and the scalar actions alone. -/
structure ScalarOrbits (π : Γ →* Gal(Ω/k)) (c : G →* MulAut H) (a : G →* MulAut K)
    (b : G →* MulAut F) : Prop where
  back : ∀ i, ExtendsLocally π (fun g => s.back (P.j g) i)
  geometric : ∀ x, ExtendsLocally π (fun g => c (P.j g) x)
  dual : ∀ y, ExtendsLocally π (fun g => a (P.j g) y)
  log : ∀ z, ExtendsLocally π (fun g => b (P.j g) z)

private theorem aux_orbit (hp : ∀ i, ExtendsLocally π (fun g => s.back (P.j g) i))
    (hc : ∀ x, ExtendsLocally π (fun g => c (P.j g) x)) (v : I → H) :
    ExtendsLocally π (fun g => s.act c (P.j g) v) := by
  apply extends_family
  intro i
  exact ((hp i).comp v).diagonal hc

private theorem full_first (r : s.Coordinates a Y)
    (ha : ∀ u, ExtendsLocally π (fun g => Y.act₀ (P.j g) u))
    (ht : ∀ x, ExtendsLocally π (fun g => s.act a (P.j g) x)) (u : U × (I → K)) :
    ExtendsLocally π (fun g => r.common.full.act₀ (P.j g) u) := by
  change ExtendsLocally π (fun g => (Y.act₀ (P.j g) u.1 *
    (r.inversion (P.j g) (s.act a (P.j g) u.2))⁻¹, s.act a (P.j g) u.2))
  simp only [P.inversion,inv_one,mul_one]
  exact (ha u.1).comp₂ (ht u.2) Prod.mk

private theorem full_second (r : s.Coordinates a Y)
    (ha : ∀ v, ExtendsLocally π (fun g => Y.act₁ (P.j g) v))
    (ht : ∀ x, ExtendsLocally π (fun g => s.act a (P.j g) x)) (v : V × (I → K)) :
    ExtendsLocally π (fun g => r.common.full.act₁ (P.j g) v) := by
  change ExtendsLocally π (fun g => (Y.act₁ (P.j g) v.1,
    s.act a (P.j g) v.2 * r.right (P.j g) v.1))
  simp only [P.right,mul_one]
  exact (ha v.1).comp₂ (ht v.2) Prod.mk

private theorem full_fill (r : s.Coordinates a Y) (v : V) (f : I → K → K) (y : G → U)
    (hy : ExtendsLocally π (fun g => y (P.j g))) :
    ExtendsLocally π (fun g => (r.correctedFill v f y).1 (P.j g)) := by
  change ExtendsLocally π (fun g => (r.inversion (P.j g) (fun i => f i (r.root i v)) *
    y (P.j g),r.right (P.j g) v))
  simp only [P.inversion,one_mul,P.right]
  exact hy.comp (fun u => (u,1))

variable {P} (o : P.ScalarOrbits π c a b) (u : W) (f₀ : I → H → H) (x : G → T)
  (v : V) (f : I → K → K) (y : G → U)
  (l : LocalLogs π (restrict P.j X) (exponential P.j p) (pull P.j (x,u)) (pull P.j (y,v)))

include o l in
theorem ScalarOrbits.full (m : s.Coordinates c X) (e : Exponential t r p w) :
    ExtendsAlong π P.j m.common.full e.full (m.correctedFill u f₀ x) (r.correctedFill v f y) where
  first := P.full_fill m u f₀ x l.first
  second := P.full_fill r v f y l.second
  geo₀ := P.full_first m l.geo₀ (P.aux_orbit o.back o.geometric)
  geo₁ := P.full_second m l.geo₁ (P.aux_orbit o.back o.geometric)
  dual₀ := P.full_first r l.dual₀ (P.aux_orbit o.back o.dual)
  log₀ := P.full_first t l.log₀ (P.aux_orbit o.back o.log)
  log₁ := P.full_second t l.log₁ (P.aux_orbit o.back o.log)

variable [Algebra.IsIntegral k Ω] [MulDistribMulAction G Ωˣ] [MulDistribMulAction Γ Ωˣ]
  {E : TorusLogCup X p Ωˣ} {χ : w.ker →* H →* Ωˣ} (D : e.Duality m E χ)
  (hj : ∀ g (z : Ωˣ), P.j g • z = g • z)
  (hd : DenseRange π) (ha : ∀ g (z : Ωˣ), π g • z = g • z)
  (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁) (hw : Function.Surjective w)
  (hx : m.common.full.IsCycle (m.correctedFill u f₀ x))
  (hy : r.common.full.IsCycle (r.correctedFill v f y))

theorem ScalarOrbits.reference :
    (o.full u f₀ x v f y l m e).cupClass hx hy D.cup (e.surj₀ h₀ hw) (e.surj₁ h₁ hw) hd ha hj =
      l.value (P.raw_cycle m u f₀ x hx) (P.raw_cycle r v f y hy) (evaluation E P.j hj) h₀ h₁ hd ha := by
  rw [ExtendsAlong.restriction]
  symm
  refine LocalLogs.transport hd ha _ _ _ h₀ h₁ _ (e.surj₀ h₀ hw) (e.surj₁ h₁ hw)
    _ _ (P.adjoint D hj) l _ _ _ ⟨1,1,?_,?_⟩
  · rw [boundary_one,mul_one,P.include_raw]
  · rw [boundary_one,mul_one,P.project_raw]

end SignedAction
end Langlands.Endoscopy.Weighted.WeylCup
