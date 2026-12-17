import Langlands.Ngo.DeltaCodimension.RootPartition
import Langlands.Ngo.DeltaCodimension.RootLabelProof
import Langlands.Ngo.DeltaCodimension.CameralSeriesProof
import Langlands.Ngo.DeltaCodimension.StratumDiscriminantProof
import Langlands.Ngo.DeltaCodimension.KummerSeriesProof
import Langlands.Ngo.Local.CameralArcProof

/-! # The Weyl orbit of root valuation labels on a regular arc -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation
open scoped Langlands.Ngo.Local

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y}

/-- In Kummer coordinates the first nonzero coefficient of each root determines
its scaled order uniquely. -/
private lemma root_orders {σ : Local.Inertia k} {ζ : k} {w : P.weylGroup}
    (E : KummerSeries k (orderOf w) σ ζ)
    {x : toralAlgebra k X →ₐ[k] Local.GeometricClosure k} {y : ℕ → Local.toralLie k X}
    (hxy : ∀ p, x p = E.embed (toralArc y p))
    {m : ι → ℕ} (hy : y ∈ cartanStratum (rootForm k P) (Local.lieAction k P w) ζ m) :
    ∀ i r, HasScaledOrder (orderOf w) r (x (toralLinear k (P.root i))) ↔ r = m i := by
  intro i r
  have hc (j : ℕ) : PowerSeries.coeff j (toralArc y (toralLinear k (P.root i))) =
      rootForm k P i (y j) := by
    simp [toralArc, toralLinear, rootForm]
  have ho : (toralArc y (toralLinear k (P.root i))).order = ↑(m i) := by
    rw [PowerSeries.order_eq_nat]
    simp only [hc]
    exact ⟨(hy.2 i).2, (hy.2 i).1⟩
  rw [hxy, E.order, ho, Nat.cast_inj, eq_comm]

/-- Translating the point conjugates monodromy and permutes the root orders.
Transitivity of the fibre accounts for all the labels. -/
private lemma labels_of_lift [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X]
    {F : ToralGenerators k P} {a : Fin (finrank ℤ X) → PowerSeries k}
    {x : toralAlgebra k X →ₐ[k] Local.GeometricClosure k}
    (hx : Local.IsCameralLift (invariantArc F a) x)
    (h : Local.HasFreeOrbit (LaurentSeries k) (toralAction k P) x)
    (horbit : ∀ y, Local.IsCameralLift (invariantArc F a) y →
      ∃! g : P.weylGroup, x.comp (toralAction k P g) = y)
    {σ : Local.Inertia k} {w : P.weylGroup} (hw : Local.cameralMonodromy P x h σ = w)
    {m : ι → ℕ} (hm : ∀ i r, HasScaledOrder (orderOf w) r (x (toralLinear k (P.root i))) ↔
      r = m i) (v : P.weylGroup) (n : ι → ℕ) :
    HasCameralLabel F a σ v n ↔
      ∃ g : P.weylGroup, v = g⁻¹ * w * g ∧ ∀ i, n i = m (P.weylGroupToPerm g i) := by
  have htrans (g : P.weylGroup) :
      Local.cameralMonodromy P (x.comp (toralAction k P g)) (h.comp g) σ = g⁻¹ * w * g := by
    rw [← hw]
    exact Local.monodromy_comp h g σ
  have horders (g : P.weylGroup) (i : ι) :
      HasScaledOrder (orderOf (g⁻¹ * w * g)) (n i)
        (x.comp (toralAction k P g) (toralLinear k (P.root i))) ↔
      n i = m (P.weylGroupToPerm g i) := by
    have he : orderOf (g⁻¹ * w * g) = orderOf w :=
      SemiconjBy.orderOf_eq g (by rw [SemiconjBy, ← mul_assoc, mul_inv_cancel_left])
    rw [he, AlgHom.comp_apply, toralAction_linear, P.weylGroup_apply_root, hm]
  constructor
  · rintro ⟨y, hy, h', hv, hn⟩
    obtain ⟨g, rfl, -⟩ := horbit y hy
    have he := hv.symm.trans (htrans g)
    refine ⟨g, he, ?_⟩
    rw [he] at hn
    exact fun i => (horders g i).mp (hn i)
  · rintro ⟨g, rfl, hn⟩
    refine ⟨_, ?_, h.comp g, htrans g, fun i => (horders g i).mpr (hn i)⟩
    intro f
    rw [AlgHom.comp_apply, f.property g, hx f]

universe u v w z

/-- The strata for a common rotation cover exactly the generically regular arcs,
and each such arc determines one Weyl orbit of labels. -/
theorem rootPartition : RootPartitionStatement.{u, v, w, z} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hb ξ hξ F a
  let S := fun w m => rootStratum F w (rootRotation P ξ w) m
  have hreg (w m) (ha : a ∈ S w m) : invariantArc F a (rootDiscriminant k P) ≠ 0 := by
    let := Fintype.ofFinite ι
    exact (stratumDiscriminant k ι X Y P F w _ m a ha).1
  by_cases ha : invariantArc F a (rootDiscriminant k P) ≠ 0
  · obtain ⟨⟨x, hx⟩, hlifts⟩ :=
      Local.cameralMonodromyOfRegularArc k ι X Y P b hb (invariantArc F a) ha
    obtain ⟨h, -, -, -, -, hrot⟩ := hlifts x hx
    obtain ⟨σ, hσ⟩ := (hrot ξ hξ).1
    have hlabel := rootLabel k ι X Y P b hb ξ σ hξ hσ
    have horders (y) (hy : Local.IsCameralLift (invariantArc F a) y)
        (h' : Local.HasFreeOrbit (LaurentSeries k) (toralAction k P) y) :
        let w := Local.cameralMonodromy P y h' σ
        ∃ m : ι → ℕ, ∀ i r, HasScaledOrder (orderOf w) r (y (toralLinear k (P.root i))) ↔
          r = m i := by
      let w := Local.cameralMonodromy P y h' σ
      have hu : (orderOf w : k) ≠ 0 := ne_zero_of_dvd_ne_zero
        (weylOrderUnit k ι X Y P b hb).2.ne_zero (Nat.cast_dvd_cast (orderOf_dvd_natCard w))
      obtain ⟨E⟩ := kummerSeries k (orderOf w) hu σ _ (hlabel w).1 (hlabel w).2.1
      obtain ⟨t, -, hyt, m, ht⟩ :=
        cameralSeries k ι X Y P b hb ξ σ hξ hσ _ ha y hy h' E
      exact ⟨m, root_orders E hyt ht⟩
    refine ⟨⟨fun _ => ?_, fun _ => ha⟩, ?_⟩
    · obtain ⟨m, hm⟩ := horders x hx h
      let w := Local.cameralMonodromy P x h σ
      exact ⟨w, m, ((hlabel w).2.2 F a m).mpr ⟨x, hx, h, rfl, fun i => (hm i _).mpr rfl⟩⟩
    · intro w m hw v n
      obtain ⟨y, hy, h', rfl, hm⟩ := ((hlabel w).2.2 F a m).mp hw
      obtain ⟨m', hm'⟩ := horders y hy h'
      have e : m = m' := funext fun i => (hm' i _).mp (hm i)
      subst m'
      obtain ⟨_, -, -, horbit, -⟩ := hlifts y hy
      exact ((hlabel v).2.2 F a n).trans (labels_of_lift hy h' horbit rfl hm' v n)
  · refine ⟨⟨fun h => (ha h).elim, ?_⟩, fun w m hw => (ha (hreg w m hw)).elim⟩
    rintro ⟨w, m, hw⟩
    exact hreg w m hw

end Langlands.Ngo.DeltaCodimension
