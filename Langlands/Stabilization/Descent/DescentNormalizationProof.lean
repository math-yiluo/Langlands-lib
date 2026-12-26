import Langlands.Stabilization.Descent.DescentNormalization

/-! # Lifting the relative boundary and removing the noncentral terms -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u

namespace DescentRelative

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D E : CoeffComplex Γ}
  (R : DescentRelative D E) (b : LocallyConstant Γ R.A) (k g : D.cycles)

private theorem last_delta (x : D.B) (σ : Γ) :
    D.g (R.delta x b k g σ) =
      D.γ σ (k.val.2.2 * g.val.2.2 / D.g x) / (k.val.2.2 * g.val.2.2 / D.g x) := by
  have hk := k.property.2.2.2.2 σ
  have hg := g.property.2.2.2.2 σ
  simp only [delta, map_mul, map_div, R.fixed, mul_one, D.naturalG, hk, hg]
  rw [div_div_div_comm, mul_div_mul_comm, mul_div_cancel_right, mul_div_cancel_right,
    div_div_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div]
  simp only [mul_left_comm, mul_comm]

private theorem cycle_middle [Subsingleton D.A] (σ τ : Γ) :
    D.β σ (k.val.2.1 τ) * k.val.2.1 σ = k.val.2.1 (σ * τ) := by
  have h := k.property.2.2.2.1 σ τ
  rw [Subsingleton.elim (k.val.1 (σ,τ)) 1, map_one, one_mul] at h
  exact h

private theorem defect_delta [Subsingleton D.A] (x : D.B) (σ τ : Γ) :
    R.j (R.defect b σ τ) = D.β σ (R.delta x b k g τ) * R.delta x b k g σ /
      R.delta x b k g (σ * τ) := by
  simp only [defect, delta, map_mul, map_div, R.equiv]
  rw [mul_mul_mul_comm ((_ / _) * _ * _),
    mul_mul_mul_comm ((_ / _) * _), mul_mul_mul_comm (_ / _),
    cycle_middle, cycle_middle, mul_div_mul_right_eq_div, mul_div_mul_right_eq_div]
  rw [show (D.β σ * D.β τ) x = D.β σ (D.β τ x) from rfl,
    mul_comm (_ / _) (x / _), div_mul_div_cancel,
    mul_div_mul_left_eq_div]

private theorem lift_relative [Subsingleton E.A] (t : E.cycles)
    (hp : R.Product b k g t) (ht : E.classOf t = 1) :
    ∃ (x : D.B) (z : D.C), z ∈ R.C ∧ k.val.2.2 * g.val.2.2 / D.g x = z ∧
      ∀ σ, R.delta x b k g σ ∈ R.p.b.ker := by
  have he : t ∈ E.boundaries := (QuotientGroup.eq_one_iff _).mp ht
  change ∃ y, E.boundary y = t.val at he
  obtain ⟨⟨u,y⟩,hy⟩ := he
  obtain ⟨x,rfl⟩ := R.onto y
  have hc : k.val.2.2 * g.val.2.2 / D.g x ∈ R.p.c.ker := by
    have e : E.g (R.p.b x) = t.val.2.2 := congrArg (fun a => a.2.2) hy
    rw [MonoidHom.mem_ker, map_div, ← hp.2, R.p.squareG, e, div_self']
  obtain ⟨z,hz,_,⟨w,hw,rfl⟩,e⟩ := Subgroup.mem_sup.mp (R.splitC hc)
  refine ⟨x*w, z, hz, ?_, ?_⟩
  · rw [map_mul, ← div_div, ← e, mul_div_cancel_right]
  · intro σ
    have hb : E.f (u σ) * E.β σ (R.p.b x) / R.p.b x = t.val.2.1 σ :=
      congrArg (fun a => a.2.1 σ) hy
    rw [Subsingleton.elim (u σ) 1, map_one, one_mul] at hb
    change R.p.b w = 1 at hw
    rw [MonoidHom.mem_ker, delta, mul_assoc (_ / _ * _), mul_assoc,
      map_mul, map_div, R.p.actB, map_mul R.p.b x, hw, mul_one]
    rw [← mul_assoc (R.j _), ← hp.1, ← hb, div_mul_div_cancel, div_self']

private theorem correction (x : D.B) (hd : D.DiscreteAction)
    (h : ∀ σ, R.delta x b k g σ ∈ R.Z ⊔ R.globalA.map R.j) :
    ∃ a : LocallyConstant Γ R.A, (∀ σ, a σ ∈ R.globalA) ∧
      ∀ σ, R.delta x b k g σ / R.j (a σ) ∈ R.Z := by
  have split (y : D.B) : ∃ a ∈ R.globalA,
      y ∈ R.Z ⊔ R.globalA.map R.j → y / R.j a ∈ R.Z := by
    by_cases hy : y ∈ R.Z ⊔ R.globalA.map R.j
    · obtain ⟨z,hz,_,⟨a,ha,rfl⟩,rfl⟩ := Subgroup.mem_sup.mp hy
      exact ⟨a,ha,fun _ => by simpa using hz⟩
    · exact ⟨1,R.globalA.one_mem,fun h' => (hy h').elim⟩
  choose f hf he using split
  have lc : IsLocallyConstant (R.delta x b k g) :=
    ((((IsLocallyConstant.const x).div (hd.2.1 x)).mul
      (b.isLocallyConstant.comp R.j)).mul k.property.2.1).mul g.property.2.1
  exact ⟨⟨_,lc.comp f⟩,fun _ => hf _,fun σ => he _ (h σ)⟩

private theorem change_delta (x : D.B) (a : LocallyConstant Γ R.A) (σ : Γ) :
    R.delta x (b / a) k g σ = R.delta x b k g σ / R.j (a σ) := by
  change x / D.β σ x * R.j (b σ / a σ) * _ * _ = _
  rw [map_div, ← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]
  rfl

private theorem change_defect (a : LocallyConstant Γ R.A) (σ τ : Γ) :
    R.defect (b / a) σ τ = R.defect b σ τ / R.defect a σ τ := by
  change σ • (b τ / a τ) * (b σ / a σ) / (b (σ * τ) / a (σ * τ)) = _
  rw [smul_div', div_mul_div_comm, div_div_div_comm]
  rfl

end DescentRelative

theorem descentNormalization : DescentNormalizationStatement.{u} := by
  intro Γ _ _ D E _ _ R b k g t hd hb hp ht
  obtain ⟨x,z,hz,hxz,hx⟩ := R.lift_relative b k g t hp ht
  have h (σ : Γ) : R.delta x b k g σ ∈ R.Z ⊔ R.globalA.map R.j := by
    refine R.splitB ⟨hx σ, ?_⟩
    change D.g (R.delta x b k g σ) ∈ R.C
    rw [R.last_delta, hxz]
    exact R.C.div_mem (R.stableC σ _ hz) hz
  obtain ⟨a,ha,he⟩ := R.correction b k g x hd h
  have hc (σ : Γ) : R.j (a σ) ∈ R.p.b.ker := R.globalMap ⟨_,ha σ,rfl⟩
  have hZ (σ : Γ) : R.delta x (b / a) k g σ ∈ R.Z := by
    rw [R.change_delta]
    exact he σ
  refine ⟨x,z,b / a,hz,hxz,?_,⟨?_,hp.2⟩,?_,?_⟩
  · intro σ
    change b σ / (b σ / a σ) ∈ R.globalA
    simpa using ha σ
  · intro σ
    have h1 : R.p.b (R.j (a σ)) = 1 := hc σ
    change t.val.2.1 σ = R.p.b (R.j (b σ / a σ) * _ * _)
    rw [hp.1]
    simp only [map_mul, map_div, h1, div_one]
  · intro σ
    refine ⟨⟨hZ σ, ?_⟩, by rw [R.last_delta, hxz]⟩
    rw [R.change_delta]
    exact R.p.b.ker.div_mem (hx σ) (hc σ)
  · intro σ τ
    constructor
    · rw [R.change_defect]
      exact R.globalA.div_mem (hb σ τ) (R.globalA.div_mem
        (R.globalA.mul_mem (R.stableA σ _ (ha τ)) (ha σ)) (ha _))
    · change R.j (R.defect (b / a) σ τ) ∈ R.Z
      rw [R.defect_delta (b / a) k g x]
      exact R.Z.div_mem (R.Z.mul_mem (R.stableZ σ _ (hZ τ)) (hZ σ)) (hZ _)

end Langlands.Stabilization.Descent
