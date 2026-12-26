import Langlands.Endoscopy.Weighted.SignedChangeSection
import Langlands.Endoscopy.Weighted.WeylTestTransport

/-! # Point norms in a chamber with a single inversion -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal WeylCup

namespace WeylCup
variable {G U V R S A B M : Type*} [Group G] [CommGroup U] [CommGroup V]
  [CommGroup R] [CommGroup S] [CommGroup A] [CommGroup B] [CommGroup M]
  [MulDistribMulAction G M] {X : TorusComplex G U V} {Y : TorusComplex G R S}
  {L : TorusComplex G A B} {p : L.Map Y} {g : G} {x : (G → U) × V} {z : (G → R) × S}

/-- One of the two point norm conditions, with its own boundary shift. -/
def ShiftedPointNorm (X : TorusComplex G U V) (g : G) (x : (G → U) × V) : Prop :=
  ∃ u, X.IsCycle (x * X.boundary u) ∧ Nonempty (PointNorm X g (x * X.boundary u))

theorem ShiftedPointNorm.test (E : TorusLogCup X p M) (hx : ShiftedPointNorm X g x)
    (hz : ShiftedPointNorm Y g z) : ReflectionTest E g x z := by
  obtain ⟨u,hu,⟨P⟩⟩ := hx
  obtain ⟨v,hv,⟨Q⟩⟩ := hz
  exact ⟨u,v,hu,hv,.ordinary (.points P Q)⟩

theorem shiftedCycle (hx : X.IsCycle x) (u : U) (hr : X.regular (x * X.boundary u).1) :
    X.IsCycle (x * X.boundary u) := by
  refine ⟨hr,fun h k => ?_,fun h => ?_⟩
  · change x.1 (h * k) * (u⁻¹ * X.act₀ (h * k) u) = x.1 h * (u⁻¹ * X.act₀ h u) *
      X.act₀ h (x.1 k * (u⁻¹ * X.act₀ k u))
    rw [hx.2.1,map_mul X.act₀,MulAut.mul_apply,map_mul,map_mul,map_inv]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv]
    abel
  · change X.d (x.1 h * (u⁻¹ * X.act₀ h u)) = (x.2 * X.d u)⁻¹ * X.act₁ h (x.2 * X.d u)
    rw [map_mul,hx.2.2,map_mul,map_inv,X.equivariant,map_mul,mul_inv_rev]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv]
    abel

theorem Coordinates.shiftedPoint (c : Coordinates X Y) (hx : X.IsCycle x)
    (hr : ∀ u, X.regular (x * X.boundary u).1) (a b : R)
    (P : PointNorm Y g (c.f.push x * Y.boundary a * Y.boundary b)) : ShiftedPointNorm X g x := by
  obtain ⟨u,hu⟩ := c.shifts x a b
  rw [← hu] at P
  exact ⟨u,shiftedCycle hx _ (hr _),⟨c.pointNorm P⟩⟩

end WeylCup

namespace RootSigns.Coordinates
variable {G I K U V : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  [Fintype I] {C : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}
  (r : s.Coordinates a C)

def changeCoords (b : I → Bool) : WeylCup.Coordinates r.common.full (r.reorient b).common.full :=
  ⟨r.change b,r.change₀_bijective b,r.change₁_bijective b⟩

variable (g : G) (i : I) (hn : ∀ k, s.neg g k = true ↔ k = i)
  (hb : s.back g i = i) (ha : ∀ t, a g t = t) (hs : ∀ x : K, ∃ y, y ^ 2 = x)

include hn in
theorem inversion_at (t : I → K) : r.inversion g t = r.coroot i (t i) := by
  classical
  change (∏ k, if s.neg g k then r.coroot k (t k) else 1) = _
  simp [hn]

include hn hb ha in
omit [Fintype I] in
theorem reflected_value (v : V) : r.root i (C.act₁ g v) = (r.root i v)⁻¹ := by
  rw [r.root_eq,hb,ha,ite_eq_left ((hn i).mpr rfl)]

include hn hb ha hs in
theorem norm_point (t : V) : ∃ u, (t * C.act₁ g t, (1 : I → K)) = u * r.common.full.act₁ g u := by
  classical
  obtain ⟨k,hk⟩ := hs (r.root i t)⁻¹
  let u : I → K := fun j => if j = i then k else 1
  refine ⟨(t,u),Prod.ext rfl ?_⟩
  change (1 : I → K) = u * (s.act a g u * r.right g t)
  funext j
  have hj : s.back g j = i ↔ j = i := by rw [← (s.back g).injective.eq_iff (a := j) (b := i),hb]
  simp only [Pi.one_apply,Pi.mul_apply,act_apply,ha,u,hj,right,MonoidHom.coe_mk,OneHom.coe_mk,hn]
  by_cases h : j = i
  · subst j
    simp only [ite_true,r.reflected_value g i hn hb ha,inv_inv,← mul_assoc,← sq,hk,inv_mul_cancel]
  · simp [h]

include hn hb ha hs in
theorem point_norm (v : V) (f : I → K → K) (y : G → U)
    (hv : ∃ t, v = t * C.act₁ g t) (hy : y g ∈ (r.coroot i).range) :
    ∃ u, Nonempty (PointNorm r.common.full g
      (r.correctedFill v f y * r.common.full.boundary u)) := by
  obtain ⟨t,rfl⟩ := hv
  let z := t * C.act₁ g t
  have hz : r.root i z = 1 := by
    unfold z
    rw [map_mul,r.reflected_value g i hn hb ha,mul_inv_cancel]
  obtain ⟨m,hm⟩ := hy
  obtain ⟨k,hk⟩ := hs (f i (r.root i z) * m)
  let u : U × (I → K) := (r.coroot i k,1)
  have hu : r.common.full.act₀ g u = u⁻¹ := by
    change (C.act₀ g (r.coroot i k) * r.left g 1, s.act a g 1) = ((r.coroot i k)⁻¹,(1 : I → K)⁻¹)
    have e := r.coroot_eq g i k
    rw [hb,ha,ite_eq_left ((hn i).mpr rfl)] at e
    rw [map_one,map_one,e,mul_one,inv_one]
  have hr : (r.correctedFill z f y).1 g = u ^ 2 := by
    apply Prod.ext
    · change r.inversion g (fun j => f j (r.root j z)) * y g = r.coroot i k ^ 2
      rw [r.inversion_at g i hn,← hm,← map_mul,← map_pow,hk]
    · change r.right g z = (1 : I → K) ^ 2
      rw [one_pow]
      funext j
      simp only [right,MonoidHom.coe_mk,OneHom.coe_mk,hn,Pi.one_apply]
      split
      · rename_i hj
        rw [(hn j).mp hj,r.reflected_value g i hn hb ha,hz,inv_one,inv_one]
      · rfl
  obtain ⟨v,hv⟩ := r.norm_point g i hn hb ha hs t
  refine ⟨u,⟨v,?_,?_⟩⟩
  · change (z, (1 : I → K)) * (C.d (r.coroot i k), (1 : I → K)) = _
    rw [r.killed]
    exact (mul_one _).trans hv
  · change (r.correctedFill z f y).1 g * (u⁻¹ * r.common.full.act₀ g u) = 1
    rw [hr,hu,← mul_inv,pow_two,mul_inv_cancel]

end RootSigns.Coordinates

namespace WeylCup.SignedAction.Words
variable {G Γ : Type} {I K U V J : Type*} [Group G] [CommGroup K] [CommGroup U] [CommGroup V]
  [Group Γ] [Fintype I] [Group J] [MulDistribMulAction G J]
  {C : TorusComplex G U V} {a : G →* MulAut K} {s : RootSigns G I}
  {L : SignedAction Γ s} {r : s.Coordinates a C} {j : U →* J} {n m : G → J}
  {g : J} {v : V} {A B : I → K} (w : L.Words r j n m g v A B)

/-- A local chamber with one inversion suffices. Only the original torus
point needs a norm, and the two chamber words need only agree modulo the
single coroot subgroup. -/
theorem shiftedPoint (b : I → Bool) (p : s.Restriction n) (q : s.Restriction m)
    (hp : p.Labels j (fun i => r.coroot i (A i)))
    (hq : q.Labels ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => r.coroot i (B i)))
    {l : p.H} {k : q.H} (hl : p.Chamber b l) (hk : q.Chamber b k)
    (f : I → K → K) (he : ∀ g i z, a g (f (s.back g i) z) = f i (a g z))
    (hf : ∀ i, f i (r.root i v) / f i (r.root i v)⁻¹ * (A i / B i) = r.root i v)
    (hr : C.regular (w.corrected f))
    (hr' : ∀ u, r.common.full.regular ((w.input f he hf hr).fill * r.common.full.boundary u).1)
    (h : G) (i : I) (hn : ∀ t, (s.reorient b).neg h t = true ↔ t = i)
    (hb : s.back h i = i) (ha : ∀ t, a h t = t) (hs : ∀ x : K, ∃ y, y ^ 2 = x)
    (hv : ∃ t, v = t * C.act₁ h t)
    (hy : normalizerRatio h (p.inChamber l h) (q.inChamber k h) g ∈ (j.comp (r.coroot i)).range) :
    ShiftedPointNorm r.common.full h (w.input f he hf hr).fill := by
  have hmem : r.wordChange b (A / B) h * w.y h ∈ ((r.reorient b).coroot i).range := by
    obtain ⟨t,ht⟩ := hy
    rw [MonoidHom.comp_apply,← w.ratio_change b p q hp hq hl hk] at ht
    have e := w.inj ht
    dsimp only [RootSigns.Coordinates.reorient]
    split
    · exact ⟨t⁻¹,by simp [e]⟩
    · exact ⟨t,e⟩
  obtain ⟨u,⟨P⟩⟩ := (r.reorient b).point_norm h i hn hb ha hs v f
    (fun g => r.wordChange b (A / B) g * w.y g) hv hmem
  apply (r.changeCoords b).shiftedPoint (w.input f he hf hr).cycle hr' (r.changeShift b v f) u
  unfold RootSigns.Coordinates.changeCoords
  dsimp only
  rw [w.change_fill b f he hf hr]
  exact P

end WeylCup.SignedAction.Words
end Langlands.Endoscopy.Weighted
