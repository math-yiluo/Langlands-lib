import Langlands.Stabilization.Ordinary.Local.FullPlaceConjugacy
import Langlands.ClassFieldTheory.Local.InvariantRelativeConjugacyProof

/-! # Invariance of the common normalization under compatible field squares -/

open CategoryTheory NumberField IsDedekindDomain Langlands.Tate
open Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

private theorem fundamental_iff_conjugate {p r : ℕ} [Fact p.Prime] [Fact r.Prime]
    (K : PadicField.{u} p) (K' : PadicField.{u} r) (L L' : Type u)
    [Field L] [Field L'] [Algebra K.Carrier L] [Algebra K'.Carrier L']
    [FiniteDimensional K.Carrier L] [FiniteDimensional K'.Carrier L']
    [IsGalois K.Carrier L] [IsGalois K'.Carrier L']
    (e : K.Carrier ≃+* K'.Carrier) (f : L ≃+* L') (h : CompatibleFieldEquivalences e f)
    (he : FullPlace.OverPadic K K' e)
    (I : ∀ (p : ℕ) [Fact p.Prime], InvariantFamily.{u,u} p)
    (hi : ∀ (p : ℕ) [Fact p.Prime], (I p).RelativeClassFormation)
    (x : relativeCohomology K.Carrier L 2) :
    IsFundamentalClass K.Carrier L ((I p).relative K L) x ↔
      IsFundamentalClass K'.Carrier L' ((I r).relative K' L')
        ((relativeConjugacy e f h 2).hom x) := by
  obtain ⟨hp, hcomm⟩ := he
  subst r
  let e' : K.Carrier ≃ₐ[Padic p] K'.Carrier := { e with commutes' := fun x => hcomm x x HEq.rfl }
  have hform := hi p
  have hinv := (I p).relativeConjugacy_of_inflationCompatibility hform.2.2.1 hform.2.2.2
  have hdeg : Module.finrank K.Carrier L = Module.finrank K'.Carrier L' := by
    rw [← IsGalois.card_aut_eq_finrank, ← IsGalois.card_aut_eq_finrank]
    exact Nat.card_congr (galoisConjugacy e f h).toEquiv
  unfold IsFundamentalClass
  rw [hdeg]
  exact iff_of_eq (congrArg (· = _) (hinv K K' L L' e' f h x).symm)

private theorem conjugate_map {G H J : Type u} [Group G] [Group H] [Group J]
    {M : Rep.{u} IntegralScalar.{u} G} {U : Rep.{u} IntegralScalar.{u} H}
    {V : Rep.{u} IntegralScalar.{u} J} (d : H →* G) (d' : J →* G)
    (q : Rep.res d M ⟶ U) (q' : Rep.res d' M ⟶ V) (e : H ≃* J)
    (f : U.V ≃ₗ[IntegralScalar.{u}] V.V)
    (h : ∀ s, f ∘ₗ U.ρ s = V.ρ (e s) ∘ₗ f)
    (hd : ∀ s, d' (e s) = d s) (hq : ∀ x : M, q'.hom x = f (q.hom x)) :
    groupCohomology.map d q 2 ≫ (groupCohomology.mapIso (A := V) (B := U) e f h 2).hom =
      groupCohomology.map d' q' 2 := by
  rw [groupCohomology.mapIso_hom, ← groupCohomology.map_comp]
  refine groupCohomology.map_congr ?_ ?_ 2
  · ext s
    change d (e.symm s) = d' s
    rw [← hd, MulEquiv.apply_symm_apply]
  · exact LinearMap.ext fun x => (hq x).symm

/-- The normalization is unchanged under simultaneous identification of the fields,
decomposition maps and multiplicative coordinates. -/
theorem fullPlaceConjugacy : FullPlaceConjugacyStatement.{u} := by
  intro F E _ _ _ _ _ _ M P Q hm I hi a
  let : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  let : Q.w.1.asIdeal.LiesOver Q.v.asIdeal := Q.w.2
  let : IsGalois (padicField P.v).Carrier (P.w.1.adicCompletion E) :=
    isGalois_adicCompletion P.v P.w.1
  let : IsGalois (padicField Q.v).Carrier (Q.w.1.adicCompletion E) :=
    isGalois_adicCompletion Q.v Q.w.1
  let : FiniteDimensional (padicField P.v).Carrier (P.w.1.adicCompletion E) :=
    FiniteExtension.local_finite P.v P.w.1
  let : FiniteDimensional (padicField Q.v).Carrier (Q.w.1.adicCompletion E) :=
    FiniteExtension.local_finite Q.v Q.w.1
  obtain ⟨e, f, h, he, hd, hq⟩ := hm
  have hmap : groupCohomology.map P.dec P.q.hom 2 ≫ (relativeConjugacy e f h 2).hom =
      groupCohomology.map Q.dec Q.q.hom 2 := by
    exact conjugate_map P.dec Q.dec P.q.hom Q.q.hom (galoisConjugacy e f h)
      (unitsConjugacy f) (unitsConjugacy_intertwines e f h) hd hq
  have ht := fundamental_iff_conjugate (padicField P.v) (padicField Q.v)
    _ _ e f h he I hi (groupCohomology.map P.dec P.q.hom 2 a)
  unfold FullPlace.Normalized
  rw [← hmap]
  exact ht

end Langlands.Stabilization.Ordinary.Local
