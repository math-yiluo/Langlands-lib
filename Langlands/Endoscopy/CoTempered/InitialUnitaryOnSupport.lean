import Langlands.Endoscopy.CoTempered.InitialUnitary
import Langlands.Endoscopy.CoTempered.InitialExchangeOnSupport

/-! # Exponent-zero identities on the support of induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open ECR Finsupp
open scoped Classical

universe w v u

variable {W : Type w} {U : Type u} {S : DerivativeSystem.{w,v} W} {j : S.Rep ↪ U}
    {b : W} {F I : Module.End ℕ (U →₀ ℕ)} {a : Equiv.Perm U}

/-- The two rank-one identities over a specified constituent of the induction. -/
theorem InitialRankOneOnSupport.atMember (R : InitialRankOneOnSupport S j a b F I) {t σ : S.Rep}
    (ht : InitialDiscrete S t) (hb : ∀ d, (b,d) ∉ S.param t)
    (hi : single (j σ) 1 ≤ I (single (j t) 1)) :
    InitialIsolatedSplit S j b F I t ∧
      single (j σ) 1 + single (a (j σ)) 1 = I (F (single (j σ) 1)) :=
  ⟨R.splitAt t ht hb σ hi,R.alternating t ht hb σ hi⟩

/-- The removal clause follows from the unitary line. Splitting and the
alternating identity are separate inputs at an isolated discrete member. -/
theorem InitialRankOneOnSupport.of_unitaryLine
    (L : UnitaryLine S j F I (Multiset.replicate 2 (b,1)) 2)
    (split : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
      InitialIsolatedSplit S j b F I t)
    (alt : ∀ t, InitialDiscrete S t → (∀ d, (b,d) ∉ S.param t) →
      ∀ σ, single (j σ) 1 ≤ I (single (j t) 1) →
        single (j σ) 1 + single (a (j σ)) 1 = I (F (single (j σ) 1))) :
    InitialRankOneOnSupport S j a b F I := by
  refine ⟨?_,fun t ht hb _ _ => split t ht hb,alt⟩
  intro σ _ hpos he _ _
  obtain ⟨k,hk⟩ := he
  obtain ⟨t,hi,_⟩ := L.remove σ (Multiset.le_count_iff_replicate_le.mp (by omega))
  exact ⟨t,hi⟩

end Langlands.Endoscopy.CoTempered
