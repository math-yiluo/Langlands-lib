import Langlands.Endoscopy.Weighted.StableLabel
import Langlands.Endoscopy.Weighted.StableParameter
import Langlands.Endoscopy.Weighted.TameDescent

/-! # The common label space of regular parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w s t g

variable {D : BasedDatum.{u,v,w}} {S : Set D.I}
  {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {k : Type t} [Field k] [Finite k] {A : FieldFrame k F} {B : TameFrame A}
  {Γ : Type g} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {ρ : Γ →* D.datum.Aut} {π₀ : Gal(AlgebraicClosure k/k) →* Γ}

/-- The target depends only on the residue data, lattice action and Levi. -/
abbrev StableLabelSpace (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (ρ : Γ →* D.datum.Aut)
    (S : Set D.I) :=
  {z : LabelOrbit D S (AlgebraicClosure k) // z.Admissible ∧ z.Stable (ρ.comp π₀)}

/-- The label graph uses the geometric inclusion of tame orbits. -/
def RegularParameter.HasLabel (b : RegularParameter π ρ S) (P : TameGrading B)
    (z : StableLabelSpace π₀ ρ S) : Prop :=
  ∃ a : TameRegularParameter B (ρ.comp π₀) S,
    B.geometricOrbit a.val = b.val ∧ HasOrbitLabel P.graded a.val z.val

/-- Surjective labelling with the prescribed graph and depth-zero test. -/
def IsRegularLabelling (P : TameGrading B)
    (f : RegularParameter π ρ S → StableLabelSpace π₀ ρ S) : Prop :=
  Function.Surjective f ∧ (∀ b z, b.HasLabel P z ↔ f b = z) ∧
    ∀ b, b.Integral ↔ (f b).val.InPiece 0

/-- Every regular parameter has a match over the other field, with
integrality preserved in both directions. -/
theorem IsRegularLabelling.matching {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'}
    {P : TameGrading B} {P' : TameGrading B'} {π' : UnramifiedQuotient L Γ}
    {f : RegularParameter π ρ S → StableLabelSpace π₀ ρ S}
    {f' : RegularParameter π' ρ S → StableLabelSpace π₀ ρ S}
    (hf : IsRegularLabelling P f) (hf' : IsRegularLabelling P' f')
    (b : RegularParameter π ρ S) :
    ∃ b' : RegularParameter π' ρ S, f' b' = f b ∧ (b'.Integral ↔ b.Integral) := by
  obtain ⟨b', hb'⟩ := hf'.1 (f b)
  exact ⟨b', hb', by rw [hf'.2.2, hf.2.2, hb']⟩

/-- A nonzero integer in the residue field remains nonzero in the
separable closure of the local field. -/
theorem FieldFrame.natCast_isUnit (A : FieldFrame k F) {n : ℕ}
    (hn : IsUnit (n : AlgebraicClosure k)) : IsUnit (n : SeparableClosure F) := by
  have hk : (n : k) ≠ 0 := by
    intro he
    apply hn.ne_zero
    simpa using congrArg (algebraMap k (AlgebraicClosure k)) he
  have hi : (n : FML.ringOfIntegers F) ≠ 0 := by
    intro he
    apply hk
    simpa using congrArg (A.residue.toRingHom.comp (IsLocalRing.residue _)) he
  have hf : (n : F) ≠ 0 := by
    intro he
    apply hi
    apply (FML.ringOfIntegers F).subtype_injective
    simpa
  simpa using (isUnit_iff_ne_zero.mpr hf).map (algebraMap F (SeparableClosure F))

/-- Realization of the common label space by regular parameters for a
finite group of symmetries whose order is prime to the characteristic. -/
def RegularLabellingStatement {D : BasedDatum.{u,v,w}} {F : Type s} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {k : Type t} [Field k] [Finite k] {A : FieldFrame k F} {B : TameFrame A}
    (P : TameGrading B) {Γ : Type g} [Group Γ] [Finite Γ] (π : UnramifiedQuotient F Γ)
    (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I) : Prop :=
  B.MatchesQuotient π.proj π₀ →
  ∀ (H : Subgroup D.datum.Aut) [Finite H], D.datum.weylGroup ≤ H →
    IsUnit (Nat.card H : AlgebraicClosure k) → (∀ γ, ρ γ ∈ H) →
    ∃! f : RegularParameter π ρ S → StableLabelSpace π₀ ρ S, IsRegularLabelling P f

theorem regularLabelling_of_lift (P : TameGrading B)
    (hact : TameOperatorStatement.{s,t}) (hdesc : TameDescentStatement.{s,t})
    (hsec : TameEquivarianceStatement.{s,t}) (halg : ToralAlgorithmStatement.{u,v,w,s,t})
    (hlift : ToralLiftStatement.{u,v,w,s,t})
    (hpar : StableParameterStatement B π π₀ ρ S) :
    RegularLabellingStatement P π π₀ ρ S := by
  intro hm H _ hw hu hρ
  have hW : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k) := by
    apply isUnit_of_dvd_unit _ hu
    exact Nat.cast_dvd_cast (Subgroup.card_dvd_of_le hw)
  have hchar : ¬ringChar k ∣ Nat.card D.datum.weylGroup := by
    rw [Algebra.ringChar_eq k (AlgebraicClosure k)]
    exact fun hd => hW.ne_zero ((ringChar.spec _ _).mpr hd)
  obtain ⟨he, hint⟩ := (hpar hm (hact B).1 (fun σ => ((hact B).2.2 σ).exists)).2
    (A.natCast_isUnit hW) hchar (hdesc B)
  obtain ⟨e, he, _⟩ := he
  have graph (b : RegularParameter π ρ S) (z : StableLabelSpace π₀ ρ S) :
      b.HasLabel P z ↔ HasOrbitLabel P.graded (e.symm b).val z.val := by
    constructor
    · rintro ⟨a, ha, hl⟩
      have hab : e a = b := Subtype.ext ((he a).trans ha)
      rwa [← hab, e.symm_apply_apply]
    · exact fun h => ⟨e.symm b, (he _).symm.trans
        (congrArg Subtype.val (e.apply_symm_apply b)), h⟩
  have aux : ∀ b : RegularParameter π ρ S, ∃ z : StableLabelSpace π₀ ρ S,
      (∀ y : StableLabelSpace π₀ ρ S, b.HasLabel P y ↔ z = y) ∧
        (b.Integral ↔ z.val.InPiece 0) := by
    intro b
    obtain ⟨z, ha, hs, hd, hg⟩ := (e.symm b).property.2.label
      (e.symm b).property.1 hact hsec halg hW P
    refine ⟨⟨z, ha, hs⟩, fun y => (graph b y).trans ((hg _).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩), ?_⟩
    have hi := hint e he P (e.symm b)
    rw [e.apply_symm_apply] at hi
    exact hi.trans (hd 0)
  choose f hf using aux
  refine ⟨f, ⟨?_, fun b => (hf b).1, fun b => (hf b).2⟩, ?_⟩
  · intro z
    obtain ⟨o, hr, hs, hl, _⟩ := z.property.2.lift z.property.1 hlift P H hw hu
      (fun γ => hρ (π₀ γ))
    let a : TameRegularParameter B (ρ.comp π₀) S := ⟨o, hr, hs⟩
    exact ⟨e a, ((hf _).1 z).mp ⟨a, (he a).symm, hl⟩⟩
  · intro g hg
    funext b
    exact (hg.2.1 b _).mp (((hf b).1 _).mpr rfl)

end Langlands.Endoscopy.Weighted
