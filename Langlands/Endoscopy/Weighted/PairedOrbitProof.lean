import Langlands.Endoscopy.Weighted.PairedOrbit
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Mathlib.Logic.Equiv.List

/-! # Descent and simultaneous transport of the orbit label relation -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {K k : Type*} [Field K] [Field k]

private theorem move_point (h : ToralUnits ψ K) {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (X : ToralPoint A K) :
    toralTransport ψ K h (weylPoint a X) = weylPoint b (toralTransport ψ K h X) :=
  toralTransport_comp h X a⁻¹ b⁻¹ (compatible_inv hab)

private theorem move_label (h : ToralUnits ψ k) {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (l : ToralLabel A k) :
    transportLabel ψ h (weylLabel a l) = weylLabel b (transportLabel ψ h l) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change (z.1, toralTransport ψ k h (weylPoint a z.2)) :: transportLabel ψ h (weylLabel a l) =
      (z.1, weylPoint b (toralTransport ψ k h z.2)) :: weylLabel b (transportLabel ψ h l)
    rw [move_point h hab, ih]

theorem transportLabel_bijective (h : ToralUnits ψ k) : Function.Bijective (transportLabel ψ h) :=
  (Equiv.listEquivOfEquiv
    (Equiv.prodCongr (Equiv.refl ℚ) (toralTransport ψ k h).toEquiv)).bijective

/-- The equivalence on geometric points descends before regularity is imposed. -/
theorem mapsToralOrbits_unique (M : LeviPair ρ) (h : ToralUnits ψ K) :
    ∃! j, MapsToralOrbits M h j := by
  let t := toralTransport ψ K h
  have he (X Y : ToralPoint A K) :
      (∃ a ∈ leviWeyl A M.first, weylPoint a X = Y) ↔
        ∃ b ∈ leviWeyl B M.second, weylPoint b (t X) = t Y := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := leviPartnerRight M a ha
      exact ⟨b, hb, (move_point h hab X).symm⟩
    · rintro ⟨b, hb, hXY⟩
      obtain ⟨a, ha, hab⟩ := leviPartnerLeft M b hb
      exact ⟨a, ha, t.injective ((move_point h hab X).trans hXY)⟩
  refine ⟨Quotient.congr t.toEquiv he, fun X => rfl, ?_⟩
  intro j hj
  apply Equiv.ext
  intro o
  obtain ⟨X, rfl⟩ := toralOrbit_surjective M.first o
  exact hj X

/-- The equivalence on lists descends using one Weyl partner for the entire list. -/
theorem mapsLabelOrbits_unique (M : LeviPair ρ) (h : ToralUnits ψ k) :
    ∃! f, MapsLabelOrbits M h f := by
  let t := Equiv.ofBijective (transportLabel ψ h) (transportLabel_bijective h)
  have he (l m : ToralLabel A k) :
      (∃ a ∈ leviWeyl A M.first, weylLabel a l = m) ↔
        ∃ b ∈ leviWeyl B M.second, weylLabel b (t l) = t m := by
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := leviPartnerRight M a ha
      exact ⟨b, hb, (move_label h hab l).symm⟩
    · rintro ⟨b, hb, hlm⟩
      obtain ⟨a, ha, hab⟩ := leviPartnerLeft M b hb
      exact ⟨a, ha, t.injective ((move_label h hab l).trans hlm)⟩
  refine ⟨Quotient.congr t he, fun l => rfl, ?_⟩
  intro f hf
  apply Equiv.ext
  intro z
  obtain ⟨l, rfl⟩ := labelOrbit_surjective M.first z
  exact hf l

/-- The same orbit equivalence acts on labels for every filtered field over `k`. -/
theorem orbitLabel_iff {M : LeviPair ρ} (P : GradedField K k)
    {hK : ToralUnits ψ K} {hk : ToralUnits ψ k}
    {j : ToralOrbit A M.first K ≃ ToralOrbit B M.second K}
    {f : LabelOrbit A M.first k ≃ LabelOrbit B M.second k}
    (hj : MapsToralOrbits M hK j) (hf : MapsLabelOrbits M hk f)
    (o : ToralOrbit A M.first K) (z : LabelOrbit A M.first k) :
    HasOrbitLabel P o z ↔ HasOrbitLabel P (j o) (f z) := by
  constructor
  · rintro ⟨X, l, rfl, rfl, h⟩
    exact ⟨_, _, (hj X).symm, (hf l).symm, ((pairedToralLabel ψ P hK hk X).2 l).mp h⟩
  · rintro ⟨Y, m, hy, hm, h⟩
    obtain ⟨X, rfl⟩ := (toralTransport ψ K hK).surjective Y
    obtain ⟨l, rfl⟩ := (transportLabel_bijective hk).2 m
    exact ⟨X, l, j.injective ((hj X).trans hy), f.injective ((hf l).trans hm),
      ((pairedToralLabel ψ P hK hk X).2 l).mpr h⟩

private theorem change_point (ρ : CommonAction ψ Γ) (h : ToralUnits ψ K)
    (γ : Γ) (s : K →ₗ[ℤ] K) (X : ToralPoint A K) :
    toralTransport ψ K h (changePoint (ρ.first γ).weightEquiv s X) =
      changePoint (ρ.second γ).weightEquiv s (toralTransport ψ K h X) := by
  unfold changePoint
  rw [toralTransport_postcomp h h, move_point h (ρ.compat γ).2.2.1]

private theorem change_label (ρ : CommonAction ψ Γ) (h : ToralUnits ψ k)
    (γ : Γ) (s : ℚ → k →ₗ[ℤ] k) (l : ToralLabel A k) :
    transportLabel ψ h (changeLabel (ρ.first γ).weightEquiv s l) =
      changeLabel (ρ.second γ).weightEquiv s (transportLabel ψ h l) := by
  simp [transportLabel, changeLabel, List.map_map, Function.comp_def, change_point ρ h]

/-- Descent of the paired graph and compatibility with the common action. -/
theorem pairedOrbit.{g, u, v, iB, xB, yB, iA, xA, yA}
    {A : BasedDatum.{iA, xA, yA}} {B : BasedDatum.{iB, xB, yB}} {ψ : Isogeny A B}
    {Γ : Type g} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {K : Type u} {k : Type v} [Field K] [Field k] (P : GradedField K k)
    (hK : ToralUnits ψ K) (hk : ToralUnits ψ k) :
    PairedOrbitStatement ρ M P hK hk := by
  refine ⟨mapsToralOrbits_unique M hK, mapsLabelOrbits_unique M hk, ?_⟩
  intro j f hj hf
  refine ⟨orbitLabel_iff P hj hf, ?_, ?_⟩
  · intro γ s X
    rw [hj, change_point ρ hK]
  · intro γ s l
    rw [hf, change_label ρ hk]

/-- Matching by some common label is equivalent on the two sides, even when
the two filtered fields have different characteristics. -/
theorem simultaneousOrbitLabel {L : Type*} [Field L] {M : LeviPair ρ}
    (P : GradedField K k) (Q : GradedField L k)
    {hK : ToralUnits ψ K} {hL : ToralUnits ψ L} (hk : ToralUnits ψ k)
    {j : ToralOrbit A M.first K ≃ ToralOrbit B M.second K}
    {j' : ToralOrbit A M.first L ≃ ToralOrbit B M.second L}
    (hj : MapsToralOrbits M hK j) (hj' : MapsToralOrbits M hL j')
    (o : ToralOrbit A M.first K) (p : ToralOrbit A M.first L) :
    (∃ z, HasOrbitLabel P o z ∧ HasOrbitLabel Q p z) ↔
      ∃ z', HasOrbitLabel P (j o) z' ∧ HasOrbitLabel Q (j' p) z' := by
  obtain ⟨f, hf, _⟩ := mapsLabelOrbits_unique M hk
  rw [f.surjective.exists]
  exact exists_congr fun z =>
    and_congr (orbitLabel_iff P hj hf o z) (orbitLabel_iff Q hj' hf p z)

/-- A lift on the first side suffices for both comparisons, with the *same*
source orbit and its prescribed image. The sets of orbits can encode additional
regularity or rationality conditions. -/
theorem simultaneousOrbitLift {L : Type*} [Field L] {M : LeviPair ρ}
    (P : GradedField K k) (Q : GradedField L k)
    {hK : ToralUnits ψ K} {hL : ToralUnits ψ L} (hk : ToralUnits ψ k)
    {j : ToralOrbit A M.first K ≃ ToralOrbit B M.second K}
    {j' : ToralOrbit A M.first L ≃ ToralOrbit B M.second L}
    (hj : MapsToralOrbits M hK j) (hj' : MapsToralOrbits M hL j')
    (U : Set (ToralOrbit A M.first K)) (V : Set (ToralOrbit A M.first L))
    (lift : ∀ p ∈ V, ∃ o ∈ U, ∃ z, HasOrbitLabel P o z ∧ HasOrbitLabel Q p z) :
    ∀ p ∈ V, ∃ o ∈ U, (∃ z, HasOrbitLabel P o z ∧ HasOrbitLabel Q p z) ∧
      ∃ z', HasOrbitLabel P (j o) z' ∧ HasOrbitLabel Q (j' p) z' := by
  intro p hp
  obtain ⟨o, ho, hz⟩ := lift p hp
  exact ⟨o, ho, hz, (simultaneousOrbitLabel P Q hk hj hj' o p).mp hz⟩

end Langlands.Endoscopy.Weighted
