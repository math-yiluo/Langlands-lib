import Langlands.Endoscopy.Weighted.DiagramEllipticDirections

/-! # Neutral coroots on an elliptic face from the induced barred group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramLieData

open Nonstandard LocalDuality Multiplicative

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

universe u

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
  {m a h b g p r : DiagramPinned F Ω} (X : DiagramLieData m a h b g)
  {D K B : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {S : EllipticRootBase D K B Γ V} (Y : EllipticRootFamily S) (L : S.Bar) (q : S.Lift)
  (s : X.D.Y →+ Additive ℂˣ)

/-- Compare the tori before passage to the elliptic covering Levi. The
    coroot comparison on the covering side is with the full ambient group. -/
structure BarredLift where
  z : S.X.fixedM
  lift : QuotientGroup.mk (S.X.s * z.val) = q.val
  ambient : X.D.Y →+ D.Y
  parameter : ∀ y, (s y).toMul = (S.X.s * z.val) (ofAdd (ambient y))
  cover : X.E.Y ≃+ B.Y
  restrict : ∀ y, ambient (X.T.f y) = S.i (S.j (cover y))
  roots : ∀ y, X.C.e y ∈ Set.range g.datum.datum.coroot → cover y ∈ Set.range B.datum.coroot
  barred : h.datum.Y ≃+ ((Y.bar L).P.Gs ((Y.proj L).project q)).datum.Y
  coroots : barred '' Set.range h.datum.datum.coroot =
    Set.range ((Y.bar L).P.Gs ((Y.proj L).project q)).datum.datum.coroot
  torus : ∀ y, ((Y.bar L).P.Gs ((Y.proj L).project q)).placement.characters
    (cover (X.C.h y)) = barred y
  star : ∀ σ : Ω ≃ₐ[F] Ω, ∃ γ : Γ, ∀ y, barred ((pinningStar h.pin σ).val.coweightEquiv y) =
    (((Y.bar L).P.Gs ((Y.proj L).project q)).action γ).val.coweightEquiv (barred y)

namespace BarredLift

variable {X Y L q s} (A : X.BarredLift Y L q s)

def projected : (Y.bar L).Y.fixedM :=
  ⟨dualProjection (S.i.comp S.j) A.z.val, (Y.bar L).levi A.z.property⟩

theorem projected_lift : QuotientGroup.mk ((Y.bar L).Y.s * A.projected.val) =
    ((Y.proj L).project q).val := by
  simp only [LiftProjection.project]
  rw [← A.lift, ← QuotientGroup.mk_mul, inv_mul_cancel_left, QuotientGroup.map_mk]
  rfl

theorem evaluation (y : X.E.Y) : X.T.dualPoint s (ofAdd y) =
    ((Y.bar L).Y.s * A.projected.val) (ofAdd (A.cover y)) := by
  change (s (X.T.f y)).toMul = _
  rw [A.parameter, A.restrict, (Y.bar L).parameter, S.parameter]
  rfl

/-- A direction of the selected Levi, expressed on the barred torus. -/
def direction (x : V) : DualDirections h.datum :=
  (S.a x).comp (A.cover.toAddMonoidHom.comp X.C.h.toLinearMap.toAddMonoidHom)

variable [Finite Γ] [FiniteDimensional ℝ V]

theorem fixed {x : V} (hx : x ∈ L.space) (σ : Ω ≃ₐ[F] Ω) (y : h.datum.Y) :
    A.direction x ((pinningStar h.pin σ).val.coweightEquiv y) = A.direction x y := by
  obtain ⟨γ, hγ⟩ := A.star σ
  let y' := (pinningStar h.pin σ).val.coweightEquiv y
  change S.a x (A.cover (X.C.h y')) = S.a x (A.cover (X.C.h y))
  rw [← sub_eq_zero, ← map_sub]
  apply Y.direction_mem_induced L q hx
  rintro _ ⟨κ, hκ, rfl⟩
  rw [ofAdd_sub, map_div, div_eq_one]
  let G := (Y.bar L).P.Gs ((Y.proj L).project q)
  change κ (ofAdd (G.placement.characters (A.cover (X.C.h y')))) =
    κ (ofAdd (G.placement.characters (A.cover (X.C.h y))))
  rw [A.torus, A.torus, hγ]
  exact DFunLike.congr_fun (hκ.2 γ) (ofAdd (A.barred y))

theorem central {x : V} (hx : x ∈ L.space) (j : h.datum.I) :
    A.direction x (h.datum.datum.coroot j) = 0 := by
  let G := (Y.bar L).P.Gs ((Y.proj L).project q)
  have hj : A.barred (h.datum.datum.coroot j) ∈ Set.range G.datum.datum.coroot := by
    rw [← A.coroots]
    exact ⟨_, ⟨j, rfl⟩, rfl⟩
  obtain ⟨k, hk⟩ := hj
  apply Y.direction_mem_induced L q hx
  rintro _ ⟨κ, hκ, rfl⟩
  change κ (ofAdd (G.placement.characters (A.cover (X.C.h (h.datum.datum.coroot j))))) = 1
  rw [A.torus, ← hk]
  exact hκ.1 k

variable {I : DiagramInnerData X p} (E : DiagramForwardEllipticFace I r)
  (full : Function.Surjective I.ambient)

include full in
/-- The actual coroots of the elliptic covering Levi lie in the selected
    barred Levi. The vanishing condition follows from ellipticity. -/
theorem in_levi (i : r.datum.I) :
    A.cover (E.small.inner.symm (r.datum.datum.coroot i)) ∈ B.datum.coroot '' L.roots := by
  let y := E.small.inner.symm (r.datum.datum.coroot i)
  have hy : X.C.e y ∈ Set.range g.datum.datum.coroot :=
    ⟨_, (E.small_coroot full i).symm⟩
  obtain ⟨j, hj⟩ := A.roots y hy
  refine ⟨j, ?_, hj⟩
  rw [RelativeLeviRoots.roots_eq_zeroRoots]
  intro x hx
  rw [hj]
  have he := E.direction_zero (A.direction x) (A.fixed hx) (A.central hx) i
  change S.a x (A.cover (X.C.h (X.C.h.symm y))) = 0 at he
  rwa [LinearEquiv.apply_symm_apply] at he

include A full in
/-- Neutrality of a coroot on the face forces a matching barred root. -/
theorem matches_of_neutral (i : r.datum.I)
    (hi : E.small.maps.dualPoint s (ofAdd (r.datum.datum.coroot i)) = 1) :
    ∃ j, E.small.lattice.MatchesRoot i j := by
  let G := (Y.bar L).P.Gs ((Y.proj L).project q)
  let y := E.small.inner.symm (r.datum.datum.coroot i)
  change X.T.dualPoint s (ofAdd y) = 1 at hi
  rw [A.evaluation] at hi
  have hm : G.placement.characters (A.cover y) ∈ Set.range G.datum.datum.coroot := by
    rw [← (Y.bar L).inducedRoots _ A.projected A.projected_lift]
    exact ⟨_, ⟨A.in_levi E full i, hi⟩, rfl⟩
  rw [← A.coroots] at hm
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hm
  have he : h.datum.datum.coroot j = X.C.h.symm y := by
    apply A.barred.injective
    rw [← A.torus (X.C.h.symm y), LinearEquiv.apply_symm_apply]
    exact hj
  have eq : E.small.index j = i := by
    apply r.datum.datum.coroot.injective
    rw [← E.small.coroots, he, LinearEquiv.apply_symm_apply]
    exact LinearEquiv.apply_symm_apply _ _
  exact ⟨j, eq ▸ E.small.matches_index j⟩

end BarredLift
end Langlands.Endoscopy.Weighted.DiagramLieData
