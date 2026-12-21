import Langlands.Endoscopy.GenericIntertwining.SameLeviGallery

/-! # Reduction of the multiplicativity of normalized same-Levi operators to rank one

If a same-Levi family `J` is multiplicative on triples where the chamber
distance is additive, the scalars `r` are nonzero and multiplicative on the
same triples, and `J_{Q|Q'} ∘ J_{Q'|Q} = r_{Q|Q'} r_{Q'|Q} J_{Q|Q}` for adjacent
`Q, Q'`, then the normalized family `r⁻¹ J` is multiplicative on all triples
(Arthur, Proposition 2.3.1, (2.3.9), at one parameter).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `S` be a set of parabolic decompositions with Levi factor `M`, `d` a chamber
distance on `S`, `J` a same-Levi family for `π` and `r Q Q' = r_{Q'|Q}` complex
scalars. If `J` is multiplicative on the triples of `S` where `d` is additive,
the `r` are nonzero on `S` and multiplicative on the same triples, and
`J_{Q|Q'} ∘ J_{Q'|Q} = r_{Q|Q'} r_{Q'|Q} J_{Q|Q}` whenever `d Q Q' = 1`, then the
family `r_{Q'|Q}⁻¹ J_{Q'|Q}` is multiplicative on `S`. -/
def SameLeviGalleryStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {M : Subgroup G} {π : Representation ℂ M V}
    (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (J : SameLeviFamily M π) (r : LeviParabolic M → LeviParabolic M → ℂ),
    ChamberDistance S d → J.AdditiveOn S d → ScalarAdditiveOn S d r →
    (∀ Q ∈ S, ∀ Q' ∈ S, r Q Q' ≠ 0) → J.AdjacentPlancherelOn S d r →
    (J.normalize r).MultiplicativeOn S

end Langlands.Endoscopy.GenericIntertwining
