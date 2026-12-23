import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit
import Langlands.Stabilization.Geometric.UnipotentCommonPlace

/-! # Admissibility and transfer at the identity part of an auxiliary group -/

noncomputable section

open Langlands.Global
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

namespace DistributionBasis

variable (D : DistributionBasis ζ V T)

/-- Even a nonorbital index over the identity has an admissible
semisimple class. -/
theorem admissibleΓ_of_identity (a : D.Γ) (h : ζ.IsUnipotentPart V a.1) :
    D.admissibleΓ a := by
  obtain ⟨j,hj⟩ := (D.mem_Γunip_iff_part a).mpr h
  obtain ⟨i,hi⟩ := G.onto V j
  change G.indices V i = j at hi
  subst j
  have he := G.weylTuple_rationalAt V i 1
  rw [map_one] at he
  unfold admissibleΓ GlobalKGroup.AdmissibleSet
  rw [hj, Z.weylTuple_image_orbit, he, admissible_singleton_iff]
  refine ⟨T.arch, (weylPolynomial_monic _ _).ne_zero, ?_⟩
  intro _ v _
  change v.valuation F (weylDiscriminant (G.component i).reductive 1) = 1
  rw [weylDiscriminant_one, map_one]

/-- All semisimple classes in the support of an extended row over the
identity satisfy the admissibility condition, as does their union. -/
theorem admissibleΔE_of_identity (δ : D.ΔE) (h : ζ.IsUnipotentPart V δ.1) :
    D.admissibleΔE δ := by
  have ha (a : D.Γ) (hg : a ∈ (D.transfer δ).support) : D.admissibleΓ a := by
    rw [transfer, Finsupp.support_embDomain] at hg
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hg
    exact D.admissibleΓ_of_identity _ h
  refine ⟨T.arch, ?_, ?_⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨a,hg,hx⟩ := Set.mem_iUnion₂.mp hx
    exact (ha a hg).2.1 ⟨x,hx,he⟩
  · rintro f ⟨x,hx,he⟩
    obtain ⟨a,hg,hx⟩ := Set.mem_iUnion₂.mp hx
    exact (ha a hg).2.2 f ⟨x,hx,he⟩

end DistributionBasis

namespace AuxiliaryTransfer

variable {D : DistributionBasis ζ V T} (E : AuxiliaryTransfer D)

/-- For a nonzero transfer of a stable basis element the semisimple part
is the identity modulo the central torus on one side exactly when it
is on the other. -/
def PreservesIdentity : Prop :=
  ∀ (d : ↥E.basis.Δ) δ, E.image d = some δ →
    (E.character.IsUnipotentPart V d.val.1 ↔ ζ.IsUnipotentPart V δ.1)

theorem PreservesIdentity.mapsPart {E : AuxiliaryTransfer D} (he : E.PreservesIdentity)
    {p : ζ.Part V} (hp : ζ.IsUnipotentPart V p)
    {q : E.character.Part V} (hq : E.character.IsUnipotentPart V q) :
    E.MapsPart q p := by
  intro j hj d hd
  exact ((he _ d hd).mp hq).unique hp

end AuxiliaryTransfer

namespace CoefficientCase

variable {A : CoefficientCase.{u,v,w,r} F} {p : A.ζ.Part A.V}

/-- Derive the auxiliary choices over the original identity part from
the smaller coefficient families and the support of transfer. -/
def LowerFamilies.identityAuxiliaries (L : A.LowerFamilies)
    (hi : UnipotentInductionStatement.{u,v,w,r}) (hp : A.ζ.IsUnipotentPart A.V p)
    (he : ∀ e, (A.C.proper.aux e).PreservesIdentity) : A.IdentityAuxiliaries p := by
  choose q hq using fun e => (hi (A := A.auxiliary e (L.C e))).1.exists
  refine ⟨L.C, L.uses, q, hq, ?_, ?_⟩
  · intro e d j h
    exact ((he e d _ h).mpr hp).unique (hq e)
  · intro e j
    exact (A.C.proper.aux e).basis.admissibleΔE_of_identity _ (hq e)

namespace PlaceLevel

variable [DecidableEq (Place F)] {L : OrbitalLevis A} (D : PlaceLevel L p V)
    (hi : UnipotentInductionStatement.{u,v,w,r})

theorem stability (h : A.G.toMultipleGroup.IsQuasiSplit) : (D.level hi).StabilityInputs :=
  ⟨(D.tensor h).1, fun i => ⟨(D.tensor h).2 i, D.stable h i, D.supported hi i⟩⟩

end PlaceLevel

namespace PlaceFamily

variable [DecidableEq (Place F)] (D : PlaceFamily.{u,v,w,r} F V)
    (hi : UnipotentInductionStatement.{u,v,w,r})

theorem testLaws (b : D.member A p) (q : FinitePlace F) (h : q ∉ (D.exceptions b).bad)
    (k : ∀ e, q ∉ (D.exceptions (D.down b e)).bad)
    (hm : A.C.proper.Matches) (he : ∀ e, (A.C.proper.aux e).PreservesIdentity)
    (hn : ∀ e, (A.C.proper.aux e).basis.RegularNormalization)
    (hb : ∀ e, (A.C.proper.aux e).basis.RegularStableBasis) :
    (D.H b).TestLaws (D.level hi b q h) (fun e => D.level hi (D.down b e) q (k e)) :=
  ⟨(D.atPlace b q h).supported hi, hm,
    fun e => (he e).mapsPart (D.atPlace b q h).identity ((D.H b).unipotent e),
    fun e => (hn e).stableSpan (hb e),
    fun e => (D.atPlace (D.down b e) q (k e)).stability hi (A.C.proper.aux e).quasiSplit⟩

end PlaceFamily
end CoefficientCase
end Langlands.Stabilization.Geometric
