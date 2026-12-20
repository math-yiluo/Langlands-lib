import Langlands.Endoscopy.Weighted.PairedMatching
import Langlands.Endoscopy.Weighted.PairedLabellingExistenceProof
import Langlands.Endoscopy.Weighted.RegularLabellingProof
import Langlands.Endoscopy.Weighted.TameFrameExistenceProof
import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.Endoscopy.Weighted.TameQuotientProof

/-! # Joint matching from tame labels and the rank bound -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard Langlands.Ngo.Nonstandard

universe u v w s

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type w} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {k : Type v} [Field k] [Finite k]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type s} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
  {P : LabelField π₀ π} {Q : LabelField π₀ π'}

/-- Supply the tame field constructions and the regular labellings of both data. -/
theorem labellingInputs (M : LeviPair ρ) (k : Type v) [Field k] [Finite k]
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    LabellingInputs M k F :=
  ⟨tameFrameExistence, tameGrading, tameQuotient,
    fun P π π₀ => regularLabelling P π π₀ _ _, fun P π π₀ => regularLabelling P π π₀ _ _⟩

/-- For any two realizations of the label graphs, a match is equality of labels. -/
theorem IsRegularLabelling.matches_iff {D : BasedDatum} {r : Γ →* D.datum.Aut} {S : Set D.I}
    {f : RegularParameter π r S → StableLabelSpace π₀ r S}
    {g : RegularParameter π' r S → StableLabelSpace π₀ r S}
    (hf : IsRegularLabelling P.grading f) (hg : IsRegularLabelling Q.grading g)
    (b : RegularParameter π r S) (c : RegularParameter π' r S) :
    RegularParameter.Matches P Q b c ↔ f b = g c := by
  constructor
  · rintro ⟨z, hb, hc⟩
    exact ((hf.2.1 b z).mp hb).trans ((hg.2.1 c z).mp hc).symm
  · intro h
    exact ⟨g c, (hf.2.1 b _).mpr h, (hg.2.1 c _).mpr rfl⟩

/-- A lift of a first-side label in either field matches simultaneously after transport. -/
theorem PairedLabelling.matching (D : PairedLabelling M π₀ P.grading π)
    (D' : PairedLabelling M π₀ Q.grading π') (hk : ToralUnits ψ (AlgebraicClosure k)) :
    PairedMatching M P Q D.transport D'.transport := by
  obtain ⟨_, _, hi, hi', he, _⟩ := pairedLabelling ρ M π₀ hk D D'
  have h₁ := IsRegularLabelling.matches_iff (P := P) (Q := Q) D.first_graph D'.first_graph
  have h₂ := IsRegularLabelling.matches_iff (P := P) (Q := Q) D.second_graph D'.second_graph
  refine ⟨hi, hi', fun b c => (h₁ b c).trans ((he b c).trans (h₂ _ _).symm), ?_, ?_, ?_⟩
  · intro b c h
    rw [← hi, ← hi', D.first_graph.2.2 b, D'.first_graph.2.2 c, (h₁ b c).mp h]
  · intro b
    obtain ⟨c, hc⟩ := D'.first_graph.1 (D.first b)
    exact ⟨c, (h₁ b c).mpr hc.symm, (h₂ _ _).mpr ((he b c).mp hc.symm)⟩
  · intro c
    obtain ⟨b, hb⟩ := D.first_graph.1 (D'.first c)
    exact ⟨b, (h₁ b c).mpr hb, (h₂ _ _).mpr ((he b c).mp hb)⟩

/-- Separate the uniform prime bound into its rank and nondivisibility tests. -/
theorem pairedPrimeBound_conditions (ψ : Isogeny A B) {p : ℕ} (hp : p.Prime)
    (hlt : pairedPrimeBound ψ < p) :
    WaldspurgerGood (max (Module.finrank ℤ A.X) (Module.finrank ℤ B.X)) p ∧
      ¬p ∣ parameterModulus ψ := by
  obtain ⟨h, h'⟩ := max_lt_iff.mp hlt
  refine ⟨⟨hp, ?_, fun _ _ hn R => rootPrimeTests_of_lt hn h R⟩,
    fun hd => h'.not_ge (Nat.le_of_dvd (parameterModulus_pos ψ) hd)⟩
  unfold eventualBound at h
  omega

/-- Compatible coordinates exist, and every compatible choice preserves matching
in both directions along the regular parameter maps. -/
theorem pairedMatching {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (k : Type v) [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (π : UnramifiedQuotient F Γ)
    (L : Type s) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] :
    PairedMatchingStatement M k π L := by
  intro hF hL hlt
  let := ringChar.charP k
  obtain ⟨hp, hd⟩ := pairedPrimeBound_conditions ψ (CharP.char_is_prime k _) hlt
  have I := labellingInputs M k F
  have J := labellingInputs M k L
  constructor
  · obtain ⟨C, C', E, E', P, Q, π₀, π', hs, ho, hP, hQ, _⟩ :=
      pairedLabellingExistence ρ M k π L _ hF hL (le_max_left _ _) (le_max_right _ _) hp hd I J
    exact ⟨π₀, π', hs, ho, ⟨⟨C, E, P, hP⟩⟩, ⟨⟨C', E', Q, hQ⟩⟩⟩
  · intro π₀ π' P Q
    obtain ⟨hg, _, _, _, _, hu, _⟩ := (parameterPrime ψ P.tame).2 hd
    obtain ⟨hg', _, _, _, _, hu', _⟩ := (parameterPrime ψ Q.tame).2 hd
    refine ⟨hg, hg', hu, hu', fun h h' => ⟨mapsRegularParameters_unique M π h,
      mapsRegularParameters_unique M π' h', ?_⟩⟩
    intro j j' hj hj'
    obtain ⟨hk, ⟨D⟩⟩ := I.paired P.grading P.matches_quotient (le_max_left _ _) (le_max_right _ _) hp hd
    obtain ⟨_, ⟨D'⟩⟩ := J.paired Q.grading Q.matches_quotient (le_max_left _ _) (le_max_right _ _) hp hd
    rw [(mapsRegularParameters_unique M π h).unique hj D.maps,
      (mapsRegularParameters_unique M π' h').unique hj' D'.maps]
    exact D.matching D' hk

end Langlands.Endoscopy.Weighted
