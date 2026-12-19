import Langlands.Endoscopy.Generic.Singleton
import Langlands.Endoscopy.Generic.PrincipalRegularProof
import Langlands.Representation.Classification.TemperedUnitarityGenericityProof
import Langlands.Representation.Whittaker.MultiplicityOneProof

/-! # The singleton case by twisted transfer -/

namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis ECR Whittaker

universe u v w i g r o t a h x y k j b q m l e f z

/-- An involution preserving a Whittaker line acts on it by a sign. -/
private theorem unitAction {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {θ : MulAut G} {π : Representation ℂ G V} (A : TwistedExtension θ π)
    {N : Subgroup G} {χ : N →* ℂˣ}
    (hχ : ∀ n : N, ∃ m : N, θ n = m.val ∧ χ m = χ n)
    (Ω : functionals N χ π) (hΩ : Ω.val ≠ 0)
    (line : ∀ ℓ : functionals N χ π, ∃ s : ℂ, ℓ = s • Ω) :
    UnitWhittakerAction (functionals N χ π) A := by
  let pull : functionals N χ π :=
    ⟨Ω.val.comp A.op.toLinearMap, by
      intro n v
      obtain ⟨m, hm, hmn⟩ := hχ n
      change Ω.val (A.op (π n.val v)) = (χ n : ℂ) * Ω.val (A.op v)
      rw [A.intertwine, hm, Ω.property m, hmn]⟩
  obtain ⟨s, hs⟩ := line pull
  have act (v : V) : Ω.val (A.op v) = s * Ω.val v :=
    congrArg (fun ℓ : functionals N χ π => ℓ.val v) hs
  have hex : ∃ v, Ω.val v ≠ 0 := by
    by_contra! hz
    exact hΩ (LinearMap.ext hz)
  obtain ⟨v, hv⟩ := hex
  have sq : s ^ 2 = 1 := by
    apply mul_right_cancel₀ hv
    rw [pow_two, mul_assoc, ← act, ← act, A.involutive, one_mul]
  refine ⟨⟨Ω, hΩ⟩, s, ?_, ?_⟩
  · rcases sq_eq_one_iff.mp sq with rfl | rfl <;> simp
  intro ℓ w
  obtain ⟨b, rfl⟩ := line ℓ
  change b * Ω.val (A.op w) = s * (b * Ω.val w)
  rw [act, mul_left_comm]

theorem singleton : SingletonStatement.{u,v,w,i,g,r,o,t,a,h,x,y,k,j,b,q,m,l,e,f,z} := by
  intro C S P packet L Irr B _ Q H _ _ _ _ _ _ _ _ μ _ U χ V _ _ π ha hi p hp E
  let := E.canonicalNormedField
  let := E.canonicalValuativeRel
  let : IsNonarchimedeanLocalField E.Carrier := E.canonicalTopologicalData.localField
  intro F _ _ σ hσ ψ hψ n
    G ν hν ρ hadm hirr ht W R X Y _ _ O _ J _ A A' c b d z a r₀ j₀ D T
    hcard hsurj hE hR hD hT hA hB hadj htrans hVarma hMW
  obtain ⟨i, hall⟩ := Fintype.card_eq_one_iff.mp hcard
  let : Unique Q.Occ := ⟨⟨i⟩, hall⟩
  obtain ⟨Ω, hΩ⟩ := ((Classification.temperedUnitarityAndGenericity.{e,z} E
    E.canonicalTopologicalData n ρ hirr ht).2 ψ).2.2
  have hact : UnitWhittakerAction (glFunctionals ψ n ρ.representation) W := by
    refine unitAction W ?_ Ω hΩ ?_
    · intro u
      refine ⟨upperTwist σ hσ (n + 1) u, rfl, ?_⟩
      apply Units.ext
      rw [standardCharacter_apply, standardCharacter_apply, upperTwist_sum, hψ]
    · intro ℓ
      exact (multiplicityOne p hp E n _ ψ ρ.representation hadm hirr Ω ℓ hΩ).exists
  rw [Fintype.sum_unique] at hR
  have hnorm := (principalRegular packet L R D (T i) A A' c (b i) d z a
    hR hE hD (hT i) hA hB hadj htrans j₀).2 ⟨r₀, hVarma hact⟩
  refine ⟨i, ?_, fun j _ => hall j, ?_⟩
  · by_contra h
    rw [hMW i, ite_eq_right h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  · obtain ⟨j, hj⟩ := hsurj 1
    intro x
    change Q.pairing i x = 1
    rw [← hall j, hj, AddChar.one_apply]

end Langlands.Endoscopy.Generic
