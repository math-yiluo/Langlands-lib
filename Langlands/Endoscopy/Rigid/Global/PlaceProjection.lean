import Langlands.Endoscopy.Rigid.Global.GaloisPlaceSystem

/-! # Retraction of the absolute orbits to an admissible level

Condition 3.3.1(3) lets us extend the projection at the places in the
finite set to an equivariant map on all positions. The retraction on the
ambient quotient detects equality of finite cocharacter classes.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open CocharacterData Finsupp

namespace PlaceSystem

universe u v w t v' w'

variable {Γ : Type u} [Group Γ] {Y : Type t} [AddCommGroup Y]
  {V : Type v} {X : Type w} [MulAction Γ X] {V' : Type v'} {X' : Type w'} [MulAction Γ X']
  (P : PlaceSystem Γ V X) (Q : PlaceSystem Γ V' X') (b : V → V')

/-- An equivariant projection with prescribed values over the smaller base.
Away from that base it can take a distinguished point to any position. -/
structure Projection where
  pos : X' → X
  dot : ∀ v, pos (Q.dot (b v)) = P.dot v
  smul : ∀ (σ : Γ) x, pos (σ • x) = σ • pos x

variable {P Q b}

namespace Projection

/-- Extend an assignment on the distinguished points by equivariance. -/
def ofStabilizers (a : V' → X) (ha : ∀ v, a (b v) = P.dot v)
    (hs : ∀ v (σ : Γ), σ • Q.dot v = Q.dot v → σ • a v = a v) : P.Projection Q b where
  pos x := Q.representative x • a (Q.base x)
  dot v := by rw [Q.representative_dot, one_smul, Q.base_dot, ha]
  smul σ x := by
    let g := σ * Q.representative x
    let r := Q.representative (σ • x)
    have hg : g • Q.dot (Q.base x) = σ • x := by
      rw [show g = _ from rfl, mul_smul, representative_spec]
    have hr : r • Q.dot (Q.base x) = σ • x := by
      simpa only [Q.base_smul] using Q.representative_spec (σ • x)
    have he : (r⁻¹ * g) • Q.dot (Q.base x) = Q.dot (Q.base x) := by
      rw [mul_smul, hg, ← hr, inv_smul_smul]
    rw [Q.base_smul, ← mul_smul]
    change r • a (Q.base x) = g • a (Q.base x)
    calc
      _ = r • (r⁻¹ * g) • a (Q.base x) := by rw [hs _ _ he]
      _ = _ := by rw [← mul_smul, mul_inv_cancel_left]

variable (p : P.Projection Q b) (C : CocharacterData Γ Y)

theorem leftInverse : Function.LeftInverse p.pos (P.lift Q b) := by
  intro x
  rw [lift, p.smul, p.dot, P.representative_spec]

theorem respects : C.RespectsAction p.pos := fun σ x =>
  ⟨1, map_one _, by rw [one_smul, p.smul]⟩

/-- Retraction on the ambient quotient. -/
def ambient : ((X' →₀ Y) ⧸ C.relations X') →ₗ[ℤ] ((X →₀ Y) ⧸ C.relations X) :=
  (C.relations X').mapQ (C.relations X) (lmapDomain Y ℤ p.pos) (p.respects C).map_relations

variable {C}

theorem ambient_transition (h : P.Compatible Q C b) (x : C.plus P.chosen) :
    p.ambient C (h.isLift.transition x).val = x.val := by
  rcases x with ⟨_, f, hf, rfl⟩
  change (C.relations X).mkQ (mapDomain p.pos (mapDomain (P.lift Q b) f)) =
    (C.relations X).mkQ f
  rw [← mapDomain_comp, show p.pos ∘ P.lift Q b = id from funext p.leftInverse, mapDomain_id]

include p in
theorem transition_injective (h : P.Compatible Q C b) : Function.Injective h.isLift.transition := by
  intro x y he
  apply Subtype.ext
  rw [← p.ambient_transition h x, ← p.ambient_transition h y, he]

end Projection

end PlaceSystem

namespace Index

open Galois

universe u t

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {i j : Index F} {Y : Type t} [AddCommGroup Y]
  {coeff : CocharacterData Gal(AlgebraicClosure F/F) Y}

local notation "Γ" => Gal(AlgebraicClosure F/F)

theorem RealizesStabilizers.exists_position (hi : i.RealizesStabilizers ι) (v : Place F) :
    ∃ x : i.PlacesAbove ι, (∀ hv : v ∈ i.places, x = (i.placeSystem ι).dot ⟨v, hv⟩) ∧
      ∀ σ : Γ, σ • (absoluteSystem ι).dot v = (absoluteSystem ι).dot v → σ • x = x := by
  by_cases hv : v ∈ i.places
  · refine ⟨(i.placeSystem ι).dot ⟨v, hv⟩, fun _ => rfl, fun σ hσ => ?_⟩
    obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ι v σ).mp hσ
    exact i.placeSystem_decomp ι ⟨v, hv⟩ τ
  obtain ⟨u, hu, w, hw⟩ := hi v (i.liftPlace ι v)
  refine ⟨⟨⟨u, hu⟩, w⟩, fun h => (hv h).elim, fun σ hσ => ?_⟩
  obtain ⟨τ, rfl⟩ := (absoluteSystem_stabilizer ι v σ).mp hσ
  have he : i.quotient (decomp ι v τ) • w = w := by
    rw [← MulAction.mem_stabilizer_iff, ← hw, i.stabilizer_liftPlace]
    exact ⟨QuotientGroup.mk τ, rfl⟩
  exact congrArg (fun z : i.Above ι u => (⟨⟨u, hu⟩, z⟩ : i.PlacesAbove ι)) he

/-- At the included places project down the tower. For all other places
extend by an orbit with the required finite stabilizer. -/
def placeProjection (hi : i.RealizesStabilizers ι) :
    (i.placeSystem ι).Projection (absoluteSystem ι) Subtype.val :=
  PlaceSystem.Projection.ofStabilizers (fun v => (hi.exists_position v).choose)
    (fun v => (hi.exists_position v.val).choose_spec.1 v.property)
    (fun v => (hi.exists_position v).choose_spec.2)

theorem toAbsolute_injective (hi : i.RealizesStabilizers ι) (h : i.Splits coeff) :
    Function.Injective (toAbsolute ι h) :=
  (placeProjection hi).transition_injective (h.absolute ι)

theorem transition_injective (hi : i.RealizesStabilizers ι) (h : i.Splits coeff) (hij : i ≤ j) :
    Function.Injective (transition ι h hij) := by
  intro x y e
  apply toAbsolute_injective hi h
  rw [← toAbsolute_transition ι h hij, LinearMap.comp_apply, LinearMap.comp_apply, e]

end Index

end Langlands.Endoscopy.Rigid.Global
