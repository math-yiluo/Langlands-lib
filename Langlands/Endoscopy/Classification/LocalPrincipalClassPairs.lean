import Langlands.Endoscopy.Classification.LocalPrincipalClasses

/-! # From a strict class cover to an equivalence on contributing orbits -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer HarmonicAnalysis MeasureTheory Hecke
open scoped Classical
universe g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}

private theorem via_common {A : Type*} [Group A] {σ : MulAut A} {p q m : A}
    (hp : (TwistedSpace.ofAut σ).IsConjugate ⊤ p m)
    (hq : (TwistedSpace.ofAut σ).IsConjugate ⊤ q m) :
    (TwistedSpace.ofAut σ).IsConjugate ⊤ p q := by
  obtain ⟨x, _, hx⟩ := hp
  obtain ⟨y, _, hy⟩ := hq
  refine ⟨x * y⁻¹, trivial, ?_⟩
  rw [TwistedSpace.conj_mul, hx, ← hy, ← TwistedSpace.conj_mul, mul_inv_cancel]
  change (1 : A)⁻¹ * q * σ 1 = q
  simp

private theorem along_common {A : Type*} [Group A] {σ : MulAut A} {p q m : A}
    (hp : (TwistedSpace.ofAut σ).IsConjugate ⊤ m p)
    (hq : (TwistedSpace.ofAut σ).IsConjugate ⊤ m q) :
    (TwistedSpace.ofAut σ).IsConjugate ⊤ p q := by
  obtain ⟨x, _, hx⟩ := hp
  obtain ⟨y, _, hy⟩ := hq
  refine ⟨x⁻¹ * y, trivial, ?_⟩
  rw [← hx, ← TwistedSpace.conj_mul, mul_inv_cancel_left, hy]

namespace Descent
variable {P : Descent G θ M τ} {K : OpenSubgroup G.X} {z h : M.X}

private theorem conj_translate (P : Descent G θ M τ) (hz : z ∈ Subgroup.center M.X)
    (u m : M.X) :
    (TwistedSpace.ofAut θ).conj (P.chart.i u) (P.chart.i (z * m)) =
      P.chart.i (z * (TwistedSpace.ofAut τ).conj u m) := by
  have ht : (TwistedSpace.ofAut τ).conj u (z * m) = z * (TwistedSpace.ofAut τ).conj u m := by
    change u⁻¹ * (z * m) * τ u = z * (u⁻¹ * m * τ u)
    rw [← mul_assoc, Subgroup.mem_center_iff.mp hz u⁻¹]
    simp only [mul_assoc]
  rw [← ht, ← P.inclusion (z * m), ← P.inclusion ((TwistedSpace.ofAut τ).conj u (z * m))]
  unfold TwistedSpace.conj
  rw [P.chart.right, P.chart.left, map_inv]

private theorem strict_reflect (hs : P.StrictAt K (z * h)) (hz : z ∈ Subgroup.center M.X)
    {m m' : M.X} (hm : m * h⁻¹ ∈ P.level K) (hm' : m' * h⁻¹ ∈ P.level K)
    (hc : (TwistedSpace.ofAut θ).IsConjugate ⊤ (P.chart.i (z * m)) (P.chart.i (z * m'))) :
    (TwistedSpace.ofAut τ).IsConjugate ⊤ m m' := by
  obtain ⟨x, _, hx⟩ := hc
  have he (y : M.X) : P.chart.i (y * h⁻¹) * P.chart.i (z * h) = P.chart.i (z * y) := by
    rw [← map_mul, ← mul_assoc, Subgroup.mem_center_iff.mp hz, mul_assoc, inv_mul_cancel_right]
  have hx' := hs.2.2.2.2 x (P.chart.i (m * h⁻¹)) (P.chart.i (m' * h⁻¹))
    ⟨hm, _, rfl⟩ ⟨hm', _, rfl⟩ (by rw [he, he]; exact hx)
  obtain ⟨u, rfl⟩ := hx'
  change (TwistedSpace.ofAut θ).conj (P.chart.i u) _ = _ at hx
  rw [conj_translate P hz] at hx
  exact ⟨u, trivial, mul_left_cancel (P.chart.inj hx)⟩

private theorem lift_conj {x : Orbit G θ} {y : Orbit M τ} (hz : z ∈ Subgroup.center M.X)
    (hc : P.Corresponds z h x y) {m : M.X}
    (hm : (TwistedSpace.ofAut τ).IsConjugate ⊤ y.point m) :
    (TwistedSpace.ofAut θ).IsConjugate ⊤ x.point (P.chart.i (z * m)) := by
  obtain ⟨v, hv, _⟩ := hc.2
  obtain ⟨u, _, hu⟩ := hm
  exact ⟨v * P.chart.i u, trivial, by rw [TwistedSpace.conj_mul, hv, conj_translate P hz, hu]⟩

private theorem coset_ne_zero [NonarchimedeanGroup M.X]
    (V : OpenSubgroup M.X) (hc : IsCompact (V : Set M.X)) (h m : M.X) :
    Jacquet.DeepLevel.coset M.haar V hc h m ≠ 0 ↔ m * h⁻¹ ∈ V := by
  change haarScale h * HeckeAlgebra.normalizedIndicator M.haar V hc (m * h⁻¹) ≠ 0 ↔ _
  have hh := left_ne_zero_of_mul_eq_one (haarScale_mul_inverse h)
  have hv := HeckeAlgebra.compactOpen_complex_mass_ne_zero M.haar V hc
  by_cases hm : m * h⁻¹ ∈ V <;> simp [HeckeAlgebra.normalizedIndicator_apply, hm, hh, hv]

theorem ClassCover.pairs [NonarchimedeanGroup G.X] [NonarchimedeanGroup M.X]
    [G.haar.IsMulRightInvariant] [M.haar.IsMulRightInvariant]
    (hs : StrictOrbitStatement.{g,b}) (hK : IsCompact (K : Set G.X))
    (hL : IsCompact (P.level K : Set M.X)) (hz : z ∈ Subgroup.center M.X)
    {I : Type*} {T : Type*} {x : I → Orbit G θ} {y : T → Orbit M τ}
    {rel : I → T → Prop} (hc : P.ClassCover K z h x y rel) :
    P.Pairs z x y (((P.chart.root (z * h) : ℂ)⁻¹) •
      Jacquet.DeepLevel.coset G.haar K hK (P.chart.i (z * h)))
      (Jacquet.DeepLevel.coset M.haar (P.level K) hL h) rel := by
  let S : Set M.X := {m | m * h⁻¹ ∈ P.level K}
  let a := fun m => P.chart.i (z * m)
  let f := ((P.chart.root (z * h) : ℂ)⁻¹) •
    Jacquet.DeepLevel.coset G.haar K hK (P.chart.i (z * h))
  let φ := Jacquet.DeepLevel.coset M.haar (P.level K) hL h
  obtain ⟨hst, dx, dy, forward, backward⟩ := hc
  have mem (m : M.X) : φ m ≠ 0 ↔ m ∈ S := coset_ne_zero (P.level K) hL h m
  have hit (j : T) : (y j).Meets φ ↔ (y j).Intersects S :=
    exists_congr fun _ => mem _
  have strict (i : I) := hs P K hK hL z h (x i) hz hst
  have chooseMate (j : {j // (y j).Meets φ}) :
      ∃ i : {i // (x i).Meets f}, rel i.val j.val ∧ P.Corresponds z h (x i.val) (y j.val) := by
    have hj := (hit j.val).mp j.property
    obtain ⟨i, hr, hi⟩ := forward j.val hj
    refine ⟨⟨i, (strict i).1.mpr ?_⟩, hr, hi⟩
    obtain ⟨u, hu⟩ := hj
    obtain ⟨t, _, ht⟩ := lift_conj hz hi ⟨u, trivial, rfl⟩
    exact ⟨_, (mem _).mpr hu, t, ht⟩
  choose e he using chooseMate
  have hinj : Function.Injective e := by
    intro j k hjk
    have hj := (hit j.val).mp j.property
    apply Subtype.ext
    apply dy j.val k.val hj
    obtain ⟨u, hu⟩ := hj
    obtain ⟨v, hv⟩ := (hit k.val).mp k.property
    have h₁ := lift_conj hz (he j).2 ⟨u, trivial, rfl⟩
    have h₂ := lift_conj hz (he k).2 ⟨v, trivial, rfl⟩
    rw [hjk] at h₁
    obtain ⟨t, _, ht⟩ := strict_reflect hst hz hu hv (along_common h₁ h₂)
    exact via_common ⟨u * t, trivial, by rw [TwistedSpace.conj_mul, ht]⟩ ⟨v, trivial, rfl⟩
  have hsurj : Function.Surjective e := by
    intro i
    obtain ⟨m, hm, t, ht⟩ := (strict i.val).1.mp i.property
    have hm' := (mem m).mp hm
    have hi : (TwistedSpace.ofAut θ).IsConjugate ⊤ (x i.val).point (a m) := ⟨t, trivial, ht⟩
    obtain ⟨j, hj⟩ := backward i.val m hm' hi
    have hy : (y j).Meets φ := by
      obtain ⟨u, _, hu⟩ := hj
      exact ⟨u, by rw [hu]; exact hm⟩
    let k : {j // (y j).Meets φ} := ⟨j, hy⟩
    refine ⟨k, Subtype.ext (dx i.val (e k).val ⟨t, m, hm', ht.symm⟩ ?_).symm⟩
    exact via_common hi (lift_conj hz (he k).2 hj)
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, fun j =>
    ⟨(he j).1, (strict (e j).val).2 (y j.val) (he j).2 j.property⟩⟩

end Descent
end Langlands.Endoscopy.Classification.PrincipalCuts
