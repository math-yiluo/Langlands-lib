import Langlands.Endoscopy.Weighted.RestrictedOrbits

/-! # Choosing integral representatives in restricted orbit lists -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup
open Filter MulAction
universe u t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace LocalOrbits
variable {G J : Type u} [Group G] [CommGroup J] {S : LangSubgroup G} {I : Type t}
    (O : S.LocalOrbits J I) (F : J →* J) (hf : ∀ a, S.frob (O.embed a) = O.embed (F a))

/-- Move a representative to the integral locus whenever its orbit meets it. -/
def adjust (i : I) : J := by
  classical
  exact if h : ∃ a, (O.embed a • O.rep i).out ∈ S.integral then h.choose else 1

theorem adjust_integral (i : I) (a : J) (ha : (O.embed a • O.rep i).out ∈ S.integral) :
    (O.embed (O.adjust i) • O.rep i).out ∈ S.integral := by
  classical
  have h : ∃ b, (O.embed b • O.rep i).out ∈ S.integral := ⟨a, ha⟩
  rw [adjust, dite_eq_left h]
  exact h.choose_spec

/-- Change representatives and adjust the twists by the corresponding boundaries. -/
def translate (a : I → J) : S.LocalOrbits J I where
  embed := O.embed
  inj := O.inj
  test := O.test
  stable := O.stable
  rep i := O.embed (a i) • O.rep i
  good i := (O.stable _ _).mpr (O.good i)
  twist i := (a i / F (a i)) * O.twist i
  equation i := by
    rw [defect_smul, hf, ← O.equation, div_eq_mul_inv, mul_assoc, mul_comm (F (a i))⁻¹,
      map_mul, map_mul, map_inv, mul_assoc]
  covers x hx z hz := by
    obtain ⟨i, b, rfl⟩ := O.covers x hx z hz
    exact ⟨i, b / a i, by rw [← mul_smul, ← map_mul, div_mul_cancel]⟩
  separate i k b c h := by
    rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul] at h
    exact O.separate _ _ _ _ h

theorem translate_level (a : I → J) (i : I) :
    (stabilizer G ((O.translate F hf a).rep i)).comap (O.translate F hf a).embed =
    (stabilizer G (O.rep i)).comap O.embed := by
  ext b
  change O.embed b • (O.embed (a i) • O.rep i) = O.embed (a i) • O.rep i ↔
    O.embed b • O.rep i = O.rep i
  rw [← mul_smul, ← map_mul, mul_comm b, map_mul, mul_smul]
  constructor
  · intro h
    simpa only [inv_smul_smul] using congrArg (fun x => (O.embed (a i))⁻¹ • x) h
  · intro h
    rw [h]

theorem translate_twist (a : I → J) (i : I) :
    (QuotientGroup.mk ((O.translate F hf a).twist i) : J ⧸ (MonoidHom.id J / F).range) =
      QuotientGroup.mk (O.twist i) := by
  have h : (QuotientGroup.mk (a i / F (a i)) : J ⧸ (MonoidHom.id J / F).range) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨a i, rfl⟩
  change (QuotientGroup.mk ((a i / F (a i)) * O.twist i) : J ⧸ (MonoidHom.id J / F).range) = _
  rw [QuotientGroup.mk_mul, h, one_mul]

include hf in
/-- For an integral representative, Lang on the model of the centralizer moves it
into the identity coset of the fixed subgroup. -/
theorem integral_base (lang : ∀ a ∈ S.integral.comap O.embed,
    ∃ b ∈ S.integral.comap O.embed, a * F b = b)
    (i : I) (hi : (O.rep i).out ∈ S.integral) :
    ∃ b ∈ S.integral.comap O.embed, O.rep i = O.embed b • (QuotientGroup.mk 1 : G ⧸ S.fixed) := by
  have hz : O.twist i ∈ S.integral.comap O.embed := by
    rw [Subgroup.mem_comap, O.equation]
    exact S.integral.div_mem hi (S.stable _ hi)
  obtain ⟨b, hb, he⟩ := lang _ hz
  have hd : S.defect (O.rep i) = O.embed b / S.frob (O.embed b) := by
    rw [← O.equation, hf, ← map_div, eq_div_iff_mul_eq'.mpr he]
  refine ⟨b, hb, ?_⟩
  have hv : (O.rep i).out = O.embed b * ((S.frob (O.embed b))⁻¹ * S.frob (O.rep i).out) := by
    rw [← mul_assoc, ← div_eq_mul_inv, ← hd, defect, div_mul_cancel]
  have hmem : (O.embed b)⁻¹ * (O.rep i).out ∈ S.fixed := by
    refine ⟨S.integral.mul_mem (S.integral.inv_mem hb) hi, ?_⟩
    apply mul_left_cancel (a := O.embed b)
    rw [map_mul, map_inv, mul_inv_cancel_left]
    exact hv.symm
  change O.rep i = QuotientGroup.mk (O.embed b * 1)
  rw [mul_one, ← QuotientGroup.out_eq' (O.rep i)]
  exact (QuotientGroup.eq.mpr hmem).symm

include hf in
theorem integral_unique (lang : ∀ a ∈ S.integral.comap O.embed,
    ∃ b ∈ S.integral.comap O.embed, a * F b = b)
    (i k : I) (hi : (O.rep i).out ∈ S.integral) (hk : (O.rep k).out ∈ S.integral) :
    i = k := by
  obtain ⟨b, _, hb⟩ := O.integral_base F hf lang i hi
  obtain ⟨d, _, hd⟩ := O.integral_base F hf lang k hk
  exact O.separate i k b⁻¹ d⁻¹ (by rw [hb, hd, map_inv, map_inv, inv_smul_smul, inv_smul_smul])

include hf in
theorem integral_level (lang : ∀ a ∈ S.integral.comap O.embed,
    ∃ b ∈ S.integral.comap O.embed, a * F b = b)
    (i : I) (hi : (O.rep i).out ∈ S.integral) :
    (stabilizer G (O.rep i)).comap O.embed = S.fixed.comap O.embed := by
  obtain ⟨b, _, hb⟩ := O.integral_base F hf lang i hi
  have h : (O.translate F hf (fun _ => b⁻¹)).rep i = QuotientGroup.mk 1 := by
    change O.embed b⁻¹ • O.rep i = _
    rw [hb, map_inv, inv_smul_smul]
  rw [← O.translate_level F hf (fun _ => b⁻¹) i, h]
  ext x
  change (QuotientGroup.mk (O.embed x * 1) : G ⧸ S.fixed) = QuotientGroup.mk 1 ↔ O.embed x ∈ S.fixed
  rw [eq_comm, QuotientGroup.eq, inv_one, one_mul, mul_one]

end LocalOrbits

namespace OrbitFamily
variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
    {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
    (O : ∀ i, (S i).LocalOrbits (J i) (I i)) (F : ∀ i, J i →* J i)
    (hf : ∀ i a, (S i).frob ((O i).embed a) = (O i).embed (F i a))

/-- Any collection of local lists with compatible Frobenius actions gives a
restricted family after changing representatives within their orbits. -/
def ofLocal : OrbitFamily S J I where
  place i := (O i).translate (F i) (hf i) (O i).adjust
  normalized := Eventually.of_forall fun i c t h => by
    change ((O i).embed t • ((O i).embed ((O i).adjust c) • (O i).rep c)).out ∈ (S i).integral at h
    rw [← mul_smul, ← map_mul] at h
    exact (O i).adjust_integral c _ h

theorem ofLocal_level (i : V) (c : I i) :
    (ofLocal O F hf).level i c = (stabilizer (G i) ((O i).rep c)).comap (O i).embed :=
  (O i).translate_level _ (hf i) _ c

end OrbitFamily
end Langlands.Endoscopy.Weighted.LangSubgroup
