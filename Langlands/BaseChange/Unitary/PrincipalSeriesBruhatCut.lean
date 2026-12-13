import Langlands.BaseChange.Unitary.PrincipalSeriesBruhatSupport
import Langlands.BaseChange.Unitary.PrincipalSeriesInflation
import Langlands.Representation.Geometric.CosetOrbitHomeomorph
import Langlands.Representation.Induction.OpenAdjunction

/-! # Principal series functions near a Bruhat representative -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries.BorelData

open Langlands.Group.RelativeWeyl
open scoped Pointwise

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] (B : BorelData G)

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
/-- The radical acts transitively on the Bruhat orbit of a normalizer representative. -/
theorem cosetOrbit_radical (x : normalizer B.borel.M) :
    Geometric.cosetOrbit B.borel.P B.borel.U (x : G) =
      Geometric.cosetOrbit B.borel.P B.borel.P (x : G) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    exact ⟨⟨u, B.borel.U_le_P u.2⟩, rfl⟩
  · rintro _ ⟨p, rfl⟩
    let m := B.decomposition.projection p
    refine ⟨⟨(m : G)⁻¹ * p, B.decomposition.projection_inv_mul_mem p⟩, ?_⟩
    apply (Induction.quotientMap_eq_iff _ _ _).mpr
    change (x : G)⁻¹ * p * ((x : G)⁻¹ * ((m : G)⁻¹ * p))⁻¹ ∈ B.borel.P
    convert B.borel.M_le_P (B.leviConj x m).2 using 1
    rw [B.leviConj_apply]
    group

/-- On the radical orbit the value of the section depends only on the quotient point. -/
theorem eval_eq_of_orbit_eq (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (x : G) (hx : ∀ h ∈ B.borel.U, x⁻¹ * h * x ∈ B.borel.P → x⁻¹ * h * x ∈ B.borel.U)
    (u v : B.borel.U)
    (he : Induction.quotientMap B.borel.P (x⁻¹ * v) =
      Induction.quotientMap B.borel.P (x⁻¹ * u)) :
    B.eval χ f (x⁻¹ * u) = B.eval χ f (x⁻¹ * v) := by
  have hp := (Induction.quotientMap_eq_iff _ _ _).mp he
  have eq : x⁻¹ * (u : G) * (x⁻¹ * (v : G))⁻¹ = x⁻¹ * ((u : G) * (v : G)⁻¹) * x := by group
  rw [eq] at hp
  have hu := hx _ (B.borel.U.mul_mem u.2 (B.borel.U.inv_mem v.2)) hp
  have h := B.eval_mul_covariant χ f ⟨_, hu⟩ 1 (x⁻¹ * v)
  simp only [Subgroup.coe_one, mul_one, map_one, Units.val_one, one_mul] at h
  rw [← eq, mul_assoc, inv_mul_cancel, mul_one] at h
  exact h

/-- Near the base point in the quotient, the value along the radical orbit is constant. -/
theorem exists_open_orbit_value [T2Space G] [SigmaCompactSpace G]
    (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (x : normalizer B.borel.M)
    (hloc : IsLocallyClosed (Geometric.cosetOrbit B.borel.P B.borel.P (x : G)))
    (hx : ∀ h ∈ B.borel.U, (x : G)⁻¹ * h * x ∈ B.borel.P → (x : G)⁻¹ * h * x ∈ B.borel.U) :
    ∃ V : Set (Induction.LeftQuotient B.borel.P), IsOpen V ∧
      Induction.quotientMap B.borel.P (x : G)⁻¹ ∈ V ∧
      ∀ u : B.borel.U, Induction.quotientMap B.borel.P ((x : G)⁻¹ * u) ∈ V →
        B.eval χ f ((x : G)⁻¹ * u) = B.eval χ f (x : G)⁻¹ := by
  obtain ⟨L, hL⟩ := B.exists_openSubgroup_eval χ f
  rw [← B.cosetOrbit_radical x] at hloc
  let p := Geometric.cosetOrbitMap B.borel.P B.borel.U (x : G)
  have ho : IsOpenMap p := Geometric.isOpenMap_cosetOrbitMap _ _ _ B.borel.closed_P
    B.borel.closed_U hloc
  obtain ⟨V, hV, heq⟩ := isOpen_induced_iff.mp
    (ho _ (L.isOpen.preimage (continuous_subtype_val (p := fun g => g ∈ B.borel.U))))
  have hi (u : B.borel.U) : Induction.quotientMap B.borel.P ((x : G)⁻¹ * u) ∈ V ↔
      ∃ v : B.borel.U, (v : G) ∈ L ∧ p v = p u := by
    change p u ∈ Subtype.val ⁻¹' V ↔ _
    rw [heq]
    rfl
  refine ⟨V, hV, ?_, ?_⟩
  · simpa only [Subgroup.coe_one, mul_one] using (hi 1).mpr ⟨1, L.one_mem, rfl⟩
  · intro u hu
    obtain ⟨v, hv, he⟩ := (hi u).mp hu
    exact (B.eval_eq_of_orbit_eq χ f x hx u v (congrArg Subtype.val he)).trans (hL _ hv _)

open scoped Classical

/-- Cut a principal series vector down to the double coset `P x⁻¹ K`. -/
def bruhatCut (χ : B.UnramifiedCharacter) (x : G) (K : OpenSubgroup G)
    (f : B.principalSeries χ) : B.principalSeries χ :=
  let q := DoubleCoset.mk B.borel.P K.toSubgroup
  let L := (B.exists_openSubgroup_eval χ f).choose
  B.principalSeriesFunction χ (fun g => if q x⁻¹ = q g then B.eval χ f g else 0)
    (by
      intro u m g
      have he : q ((u : G) * m * g) = q g := DoubleCoset.mk_mem_mul
        ⟨_, B.borel.P.mul_mem (B.borel.U_le_P u.2) (B.borel.M_le_P m.2)⟩ g
      rw [he, B.eval_mul_covariant]
      split <;> simp)
    (K ⊓ L) (by
      intro k hk g
      have he : q (g * k) = q g := DoubleCoset.mk_mul_mem ⟨k, hk.1⟩ g
      rw [he, (B.exists_openSubgroup_eval χ f).choose_spec k hk.2 g])

theorem eval_bruhatCut (χ : B.UnramifiedCharacter) (x : G) (K : OpenSubgroup G)
    (f : B.principalSeries χ) (g : G) :
    B.eval χ (B.bruhatCut χ x K f) g =
      if DoubleCoset.mk B.borel.P K.toSubgroup x⁻¹ = DoubleCoset.mk B.borel.P K.toSubgroup g
      then B.eval χ f g else 0 := rfl

/-- Any sufficiently small cut is supported in the specified open union, and its values
along the radical orbit are zero or one if the value at the base point is one. -/
theorem exists_bruhatCut [T2Space G] [SigmaCompactSpace G]
    (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (x : normalizer B.borel.M)
    (hloc : IsLocallyClosed (Geometric.cosetOrbit B.borel.P B.borel.P (x : G)))
    (hx : ∀ h ∈ B.borel.U, (x : G)⁻¹ * h * x ∈ B.borel.P → (x : G)⁻¹ * h * x ∈ B.borel.U)
    (hf : B.eval χ f (x : G)⁻¹ = 1)
    (S : Set (Induction.LeftQuotient B.borel.P)) (hS : IsOpen S)
    (hs : Induction.quotientMap B.borel.P (x : G)⁻¹ ∈ S) :
    ∃ L : OpenSubgroup G, ∀ K : OpenSubgroup G, K ≤ L →
      (∀ g, B.eval χ (B.bruhatCut χ x K f) g ≠ 0 → Induction.quotientMap B.borel.P g ∈ S) ∧
      B.eval χ (B.bruhatCut χ x K f) (x : G)⁻¹ = 1 ∧
      ∀ u : B.borel.U, 0 ≤ (B.eval χ (B.bruhatCut χ x K f) ((x : G)⁻¹ * u)).re := by
  obtain ⟨V, hV, hv, hu⟩ := B.exists_open_orbit_value χ f x hloc hx
  let p := fun g : G => Induction.quotientMap B.borel.P ((x : G)⁻¹ * g)
  have hp : Continuous p := continuous_quotient_mk'.comp (continuous_const.mul continuous_id)
  have h1 : (1 : G) ∈ p ⁻¹' (S ∩ V) := by simpa [p] using And.intro hs hv
  obtain ⟨L, hL⟩ := NonarchimedeanGroup.is_nonarchimedean _
    (((hS.inter hV).preimage hp).mem_nhds h1)
  refine ⟨L, fun K hK => ?_⟩
  have he (g : G) (hg : B.eval χ (B.bruhatCut χ x K f) g ≠ 0) :
      Induction.quotientMap B.borel.P g ∈ S ∩ V := by
    rw [B.eval_bruhatCut] at hg
    split at hg
    · rename_i eq
      obtain ⟨b, hb, k, hk, rfl⟩ := DoubleCoset.eq.mp eq
      have heq : p k = Induction.quotientMap B.borel.P (b * (x : G)⁻¹ * k) := by
        apply (Induction.quotientMap_eq_iff _ _ _).mpr
        rw [mul_assoc b, mul_inv_cancel_right]
        exact hb
      rw [← heq]
      exact hL (hK hk)
    · contradiction
  refine ⟨fun g hg => (he g hg).1, by rw [B.eval_bruhatCut, ite_eq_left rfl, hf], fun u => ?_⟩
  by_cases hn : B.eval χ (B.bruhatCut χ x K f) ((x : G)⁻¹ * u) = 0
  · simp [hn]
  · rw [B.eval_bruhatCut, hu u (he _ hn).2, hf]
    split <;> simp

end Langlands.BaseChange.Unitary.PrincipalSeries.BorelData
