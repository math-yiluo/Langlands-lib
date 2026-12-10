import Langlands.Geometry.Manifold.LinearLieGroup.ConjugationPushforward

/-! # The finite fibres of regular conjugation over a torus -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TwistedWeyl

open Langlands.LinearLieGroup Langlands.QuotientIntegration Set

variable {A : Type*} [NormedRing A] {G : Subgroup Aˣ}
variable {H : Subgroup G} (hc : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
variable (S : Set H)

/-- The fibre of the conjugation map with the parameter restricted to `S`. -/
abbrev OrbitFibre (y : G) :=
  {z : LeftQuotient H × H // z.2 ∈ S ∧ conjOrbitMap H hc z = y}

private theorem conjugator_mem_normalizer {a b x : G} (ha : Subgroup.centralizer {a} = H)
    (hb : Subgroup.centralizer {b} = H) (h : x⁻¹ * a * x = b) : x ∈ Subgroup.normalizer (H : Set G) := by
  have he : MulAut.conj x⁻¹ a = b := by simpa only [MulAut.conj_apply, inv_inv] using h
  rw [Subgroup.mem_normalizer_iff'']
  intro c
  have hec : MulAut.conj x⁻¹ c = x⁻¹ * c * x := by rw [MulAut.conj_apply, inv_inv]
  constructor
  · intro hm
    have hca : Commute c a := Subgroup.mem_centralizer_singleton_iff.mp (ha.symm ▸ hm)
    have he' := hca.map (MulAut.conj x⁻¹)
    rw [hec, he] at he'
    exact hb ▸ Subgroup.mem_centralizer_singleton_iff.mpr he'
  · intro hm
    have hcb := Subgroup.mem_centralizer_singleton_iff.mp (hb.symm ▸ hm)
    rw [← hec, ← he] at hcb
    exact ha ▸ Subgroup.mem_centralizer_singleton_iff.mpr
      (Commute.of_map (MulAut.conj x⁻¹).injective hcb)

/-- Projection to the coset coordinate identifies a regular fibre with the cosets of
the normalizer when the allowed parameters are invariant under the normalizer. -/
def orbitFibreEquiv_normalizer
    (hC : ∀ u ∈ S, Subgroup.centralizer {(u : G)} = H)
    (hS : ∀ (x : Subgroup.normalizer (H : Set G)) (u : H) (_hu : u ∈ S),
      (⟨x.val * u.val * x.val⁻¹,
        (Subgroup.mem_normalizer_iff.mp x.2 u.val).mp u.2⟩ : H) ∈ S)
    (a : H) (ha : a ∈ S) :
    OrbitFibre hc S a ≃ Set.range (fun x : Subgroup.normalizer (H : Set G) => leftQuotientMap H x) := by
  let p : OrbitFibre hc S a → Set.range (fun x : Subgroup.normalizer (H : Set G) => leftQuotientMap H x) := fun z =>
    ⟨z.val.1, by
      obtain ⟨x, hx⟩ := (leftQuotient_isOpenQuotientMap H).surjective z.val.1
      refine ⟨⟨x, conjugator_mem_normalizer (hC z.val.2 z.2.1) (hC a ha) ?_⟩, hx⟩
      rw [← conjOrbitMap_mk H hc x z.val.2, hx]
      exact z.2.2⟩
  apply Equiv.ofBijective p
  constructor
  · intro z z' hz
    have hq : z.val.1 = z'.val.1 := congrArg Subtype.val hz
    obtain ⟨x, hx⟩ := (leftQuotient_isOpenQuotientMap H).surjective z.val.1
    have he := z.2.2.trans z'.2.2.symm
    change conjOrbitMap H hc (z.val.1, z.val.2) = conjOrbitMap H hc (z'.val.1, z'.val.2) at he
    rw [← hq, ← hx, conjOrbitMap_mk, conjOrbitMap_mk] at he
    exact Subtype.ext (Prod.ext hq (Subtype.ext (mul_left_cancel (mul_right_cancel he))))
  · rintro ⟨q, x, rfl⟩
    let t : H := ⟨x.val * a.val * x.val⁻¹, (Subgroup.mem_normalizer_iff.mp x.2 a.val).mp a.2⟩
    refine ⟨⟨(leftQuotientMap H x, t), hS x a ha, ?_⟩, rfl⟩
    rw [conjOrbitMap_mk]
    change x.val⁻¹ * (x.val * a.val * x.val⁻¹) * x.val = a.val
    group

private theorem conjOrbitMap_rightTranslate (x : G) (q : LeftQuotient H) (u : H) :
    conjOrbitMap H hc (rightTranslate H x q, u) = x⁻¹ * conjOrbitMap H hc (q, u) * x := by
  obtain ⟨y, rfl⟩ := (leftQuotient_isOpenQuotientMap H).surjective q
  change conjOrbitMap H hc (leftQuotientMap H (y * x), u) = _
  rw [conjOrbitMap_mk, conjOrbitMap_mk]
  group

/-- Conjugating the target conjugates its orbit fibre by right translation of the cosets. -/
def orbitFibreEquiv_conjugate (a x : G) :
    OrbitFibre hc S a ≃ OrbitFibre hc S (x⁻¹ * a * x) where
  toFun z := ⟨(rightTranslate H x z.val.1, z.val.2), z.2.1, by
    rw [conjOrbitMap_rightTranslate, z.2.2]⟩
  invFun z := ⟨((rightTranslate H x).symm z.val.1, z.val.2), z.2.1, by
    have he := conjOrbitMap_rightTranslate hc x ((rightTranslate H x).symm z.val.1) z.val.2
    rw [(rightTranslate H x).apply_symm_apply, z.2.2] at he
    exact mul_left_cancel (mul_right_cancel he.symm)⟩
  left_inv z := Subtype.ext (Prod.ext ((rightTranslate H x).symm_apply_apply _) rfl)
  right_inv z := Subtype.ext (Prod.ext ((rightTranslate H x).apply_symm_apply _) rfl)

/-- The other projection of a regular fibre records exactly the parameters in the class. -/
def orbitFibreEquiv_parameters
    (hC : ∀ u ∈ S, Subgroup.centralizer {(u : G)} = H) (y : G) :
    OrbitFibre hc S y ≃ {u : H // u ∈ S ∧ ∃ x : G, x⁻¹ * (u : G) * x = y} := by
  let p : OrbitFibre hc S y → {u : H // u ∈ S ∧ ∃ x : G, x⁻¹ * (u : G) * x = y} := fun z =>
    ⟨z.val.2, z.2.1, by
      obtain ⟨x, he⟩ := (leftQuotient_isOpenQuotientMap H).surjective z.val.1
      refine ⟨x, ?_⟩
      rw [← conjOrbitMap_mk H hc x z.val.2, he]
      exact z.2.2⟩
  apply Equiv.ofBijective p
  constructor
  · intro z z' he
    have hu : z.val.2 = z'.val.2 := congrArg Subtype.val he
    obtain ⟨x, hx⟩ := (leftQuotient_isOpenQuotientMap H).surjective z.val.1
    obtain ⟨x', hx'⟩ := (leftQuotient_isOpenQuotientMap H).surjective z'.val.1
    refine Subtype.ext (Prod.ext ?_ hu)
    rw [← hx, ← hx', leftQuotientMap_eq_iff, ← hC z.val.2 z.2.1,
      Subgroup.mem_centralizer_singleton_iff]
    have hz := z.2.2.trans z'.2.2.symm
    change conjOrbitMap H hc (z.val.1, z.val.2) = conjOrbitMap H hc (z'.val.1, z'.val.2) at hz
    rw [← hx, ← hx', ← hu, conjOrbitMap_mk, conjOrbitMap_mk] at hz
    have h := congrArg (fun c : G => x' * c * x⁻¹) hz
    change x' * x⁻¹ * z.val.2.val = z.val.2.val * (x' * x⁻¹)
    calc
      _ = x' * (x⁻¹ * z.val.2.val * x) * x⁻¹ := by group
      _ = x' * (x'⁻¹ * z.val.2.val * x') * x⁻¹ := h
      _ = _ := by group
  · rintro ⟨u, hu, x, hx⟩
    refine ⟨⟨(leftQuotientMap H x, u), hu, ?_⟩, rfl⟩
    rwa [conjOrbitMap_mk]

end Langlands.RealReductive.TwistedWeyl
