import Langlands.Endoscopy.Weighted.ReferenceContinuousValue

/-! # Continuous comparison of reference words over one Galois group -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open groupCohomology BrauerComparison Principal

private theorem class_congr {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
    [Algebra.IsIntegral F Ω] {a b : Gal(Ω/F) × Gal(Ω/F) → Ωˣ} (e : a = b)
    (ha : IsLocallyConstant a) (ca : IsMulCocycle₂ a)
    (hb : IsLocallyConstant b) (cb : IsMulCocycle₂ b) : galoisClass ha ca = galoisClass hb cb := by
  subst b
  rfl

section Restriction
variable {F Ω W H : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsIntegral F Ω]
  [Group W] [Group H] [MulDistribMulAction W Ωˣ] [MulDistribMulAction H Ωˣ]
  {π : W →* Gal(Ω/F)} {q : H →* Gal(Ω/F)} (hd : DenseRange π) (hq : DenseRange q)
  (ha : ∀ w (a : Ωˣ), π w • a = w • a) (hb : ∀ g (a : Ωˣ), q g • a = g • a)
  {U V A B R S : Type*} [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B]
  [CommGroup R] [CommGroup S] {X : TorusComplex W U V} {L : TorusComplex W A B}
  {Y : TorusComplex W R S} {p : L.Map Y} {x : (W → U) × V} {z : (W → R) × S}
  (r : LocalLogs π X p x z) (j : H →* W) (hj : ∀ g, π (j g) = q g)

omit [Algebra.IsIntegral F Ω] [MulDistribMulAction W Ωˣ] [MulDistribMulAction H Ωˣ] in
include r hj in
theorem LocalLogs.along : ExtendsAlong q j X p x z :=
  r.pull j id continuous_id hj

include hj in
theorem LocalLogs.reindex (hx : X.IsCycle x) (hz : Y.IsCycle z)
    (E : TorusLogCup X p Ωˣ) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
    (hc : ∀ g (a : Ωˣ), j g • a = g • a) :
    r.value hx hz E h₀ h₁ hd ha =
      (r.along j hj).restricted.value (cycle j hx) (cycle j hz) (evaluation E j hc) h₀ h₁ hq hb := by
  rw [← ExtendsAlong.restriction hq hb E h₀ h₁ hx hz hc (r.along j hj)]
  let a := r.square hx hz h₀ h₁ E
  let b := (r.along j hj).square hx hz h₀ h₁ E
  have e : a.lift = b.lift := by
    let : TopologicalSpace Ωˣ := ⊥
    let : DiscreteTopology Ωˣ := ⟨rfl⟩
    apply (hq.prodMap hq).equalizer a.lc.continuous b.lc.continuous
    funext ⟨s,t⟩
    change a.lift (q s,q t) = b.lift (q s,q t)
    rw [← hj,← hj]
    exact (a.restrict (j s,j t)).trans (by
      rw [hj,hj]
      exact (b.restrict (s,t)).symm)
  unfold LocalLogs.value ExtendsAlong.cupClass ExtendsLocally.unitClass
  exact class_congr e _ _ _ _

end Restriction

namespace WordPair
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {W H : Type} [Group W] [Group H]
  [MulDistribMulAction W (SeparableClosure F)ˣ] [MulDistribMulAction H (SeparableClosure F)ˣ]
  {π : W →* Gal(SeparableClosure F/F)} {q : H →* Gal(SeparableClosure F/F)}
  (d : IsWeilProjection π) (d' : IsWeilProjection q)
  (ha : ∀ (w : W) (a : (SeparableClosure F)ˣ), Units.map (π w).toMonoidHom a = w • a)
  (hb : ∀ (g : H) (a : (SeparableClosure F)ˣ), Units.map (q g).toMonoidHom a = g • a)
  {ι : H2 (Rep.ofMulDistribMulAction W (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {κ : H2 (Rep.ofMulDistribMulAction H (SeparableClosure F)ˣ) →+ Additive ℂˣ}
  {P Q : WordPair W (SeparableClosure F)ˣ ι} {T : WordPair H (SeparableClosure F)ˣ κ}
  (r : LocalLogs π P.X P.p P.x P.z) (s : LocalLogs π Q.X Q.p Q.x Q.z)

/-- Geometric transport gives the boundary in the reverse direction
from `LocalLogs.transport`, so use the inverse translating element. -/
def Move.translations (m : P.Move Q) : LocalLogs.Translations m.g m.f P.x P.z Q.x Q.z where
  u := m.geom.shift⁻¹
  v := m.dual.shift
  geom := by
    conv_rhs => lhs; rw [m.geom.boundary]
    have h : Q.X.boundary m.geom.shift⁻¹ = (Q.X.boundary m.geom.shift)⁻¹ := by
      apply Prod.ext
      · funext g
        simp [TorusComplex.boundary,mul_comm]
      · exact map_inv _ _
    rw [h,mul_inv_cancel_right]
  dual := m.dual.boundary

theorem Move.continuous_eq (m : P.Move Q) :
    P.continuousValue d ha r = Q.continuousValue d ha s :=
  LocalLogs.transport d.dense ha P.hx P.hz P.E P.h₀ P.h₁ Q.E Q.h₀ Q.h₁
    m.g m.f m.adj r s Q.hx Q.hz m.translations

/-- The change of acting group respects the projection to the Galois group.
The two word transports run in opposite directions. -/
structure OverGalois (π : W →* Gal(SeparableClosure F/F)) (q : H →* Gal(SeparableClosure F/F))
    (P : WordPair W (SeparableClosure F)ˣ ι) (T : WordPair H (SeparableClosure F)ˣ κ) where
  j : H →* W
  proj : ∀ g, π (j g) = q g
  coeff : ∀ g (a : (SeparableClosure F)ˣ), j g • a = g • a
  move : (P.reindex j coeff κ).Move T

theorem OverGalois.continuous_eq (s' : LocalLogs q T.X T.p T.x T.z) (m : OverGalois π q P T) :
    P.continuousValue d ha r = T.continuousValue d' hb s' :=
  (LocalLogs.reindex d.dense d'.dense ha hb r m.j m.proj P.hx P.hz P.E P.h₀ P.h₁ m.coeff).trans
    (m.move.continuous_eq d' hb (r.along m.j m.proj).restricted s')

end WordPair
end Langlands.Endoscopy.Weighted.WeylCup
