import Langlands.Endoscopy.CoTempered.ComponentFunctors
import Langlands.Endoscopy.CoTempered.RationalExponentReflectionProof
import Langlands.Representation.Classification.LeftCuspidalDerivative.PieceTools
import Langlands.Representation.Filtration.CoarseJacquetFactorization
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Aubert.General.JacquetCokernelTransport
import Langlands.Representation.Aubert.Twisted.IndexTwoPieces
import Langlands.Endoscopy.Tempered.ResidualSplittingProof

/-! # Restricting and lifting supercuspidal factors of Jacquet constituents -/

noncomputable section
set_option maxHeartbeats 1250000
namespace Langlands.Endoscopy.CoTempered
open Aubert.General GenericIntertwining GenericIntertwining.Component
open WeylBranchPieces AubertLevi GeneralLinear FiniteTensorFiltration
open Langlands.Classification.LeftCuspidalDerivative

universe u v

namespace ComponentFunctors

variable {G E B : Type u} [Group G] [TopologicalSpace G] [Group B] [TopologicalSpace B]
  [Field E] [tE : TopologicalSpace E] {n : ℕ}

/-- Recover an irreducible tensor constituent with prescribed supercuspidal first
factor from its occurrence on restriction to that factor. -/
theorem recover [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G]
    [TotallyDisconnectedSpace G] (T : LocalFieldData E) (hT : T.topology = tE) (hn : 0 < n)
    (e : G ≃ₜ* GeneralLinear n E × B) (W : SmoothRep.{0,u,v} ℂ G)
    (hfl : W.HasFiniteLength) (ha : W.IsAdmissible)
    (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear n E)) (hi : ρ.IsIrreducible)
    (hc : IsSupercuspidal ρ.representation)
    (hs : IsSubquotient (W.representation.comp (first e)) ρ.representation) :
    ∃ σ : SmoothRep.{0,u,v} ℂ B, (productAction e ρ σ).IsIrreducible ∧
      IsSubquotient W.representation (productAction e ρ σ) := by
  subst tE
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  obtain ⟨_, _, _, _⟩ := second_topology e
  have he : Continuous (first e) := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨X, hx, hX, hsX⟩ := exists_irreducible_of_isSubquotient_map_of_finiteLength
    (restrictionFunctor_preservesFiniteLengthShortExact (first e) he) hfl hi
    (SmoothRep.isSubquotient_iff_representation.mpr hs)
  have hXa := SmoothRep.isAdmissible_of_subquotient_of_compactOpenCofinal
    (compactOpenCofinal_of_nonarchimedean G) ha hX
  have hYa := isAdmissible_comp_continuousMulEquiv X.representation e.symm hXa
  have hYi := (isIrreducible_comp_continuousMulEquiv_iff X.representation e.symm).mpr hx
  obtain ⟨j, hj⟩ := cuspidal_embedding_prod T hn _ ρ.representation hYa hi hc
    (SmoothRep.isSubquotient_iff_representation.mp hsX)
  obtain ⟨σ, _, _, ⟨q⟩⟩ := factor_of_embedding _ ρ.representation hYi hYa hi hc.1 j hj
  let r := (compSymmComp X.representation e.symm.toMulEquiv).symm.trans (compCongr q e.toMonoidHom)
  exact ⟨σ, CyclicExtraction.irreducible_of_equiv r hx,
    (SmoothRep.isSubquotient_iff_representation.mp hX).of_equiv_right r⟩

/-- The first factor of any irreducible tensor constituent occurs on restriction. -/
theorem project_first (e : G ≃ₜ* GeneralLinear n E × B) (W : SmoothRep.{0,u,v} ℂ G)
    (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear n E)) (σ : SmoothRep.{0,u,v} ℂ B)
    (hi : (productAction e ρ σ).IsIrreducible)
    (hs : IsSubquotient W.representation (productAction e ρ σ)) :
    IsSubquotient (W.representation.comp (first e)) ρ.representation := by
  exact (hs.comp (first e)).trans (first_subquotient e ρ σ hi (ContinuousMulEquiv.refl _) 1
    (first e) (fun g => by simp))

/-- The finite-length input for the restricted ambient representation follows
from Clifford theory, including in the two-summand case. -/
theorem length {H : Subgroup G} (d : Aubert.Twisted.IndexTwo H) (π : SmoothRep.{0,u,v} ℂ G)
    (hi : π.IsIrreducible) : (SmoothRep.restrictSubgroup H π).HasFiniteLength := by
  let := d.normal
  let := d.finiteIndex
  have := FiniteIndexRestriction.finite_asModule π.representation H hi
  have := FiniteIndexRestriction.isSemisimpleModule_asModule π.representation H hi
  change IsFiniteLength (MonoidAlgebra ℂ H) (Representation.asModule (π.representation.comp H.subtype))
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

/-- Finite length and admissibility ascend from a continuous pullback. -/
theorem ascend (f : B →* G) (hf : Continuous f) (W : SmoothRep.{0,u,v} ℂ G)
    (Y : SmoothRep.{0,u,v} ℂ B) (e : Y.representation.Equiv (W.representation.comp f))
    (hl : Y.HasFiniteLength) (ha : Y.IsAdmissible) : W.HasFiniteLength ∧ W.IsAdmissible := by
  let ρ := W.representation
  constructor
  · let eG := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)
    let eB := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ.comp f)
    let i : Subrepresentation ρ ↪o Subrepresentation (ρ.comp f) :=
      { toFun := fun S => ⟨S.toSubmodule, fun b _ hv => S.apply_mem_toSubmodule (f b) hv⟩
        inj' := fun S T h => Subrepresentation.toSubmodule_injective
          (congrArg (fun S : Subrepresentation (ρ.comp f) => S.toSubmodule) h)
        map_rel_iff' := Iff.rfl }
    let j := (eG.symm.toOrderEmbedding.comp i).comp eB.toOrderEmbedding
    have h : IsFiniteLength (MonoidAlgebra ℂ B) (Representation.asModule (ρ.comp f)) :=
      (repAsModuleEquiv e).isFiniteLength hl
    obtain ⟨hN, hA⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
    exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
      ⟨isNoetherian_mk j.wellFoundedGT, j.wellFoundedLT⟩
  · refine ⟨W.isSmooth, fun K => ?_⟩
    let U := K.comap f hf
    have : Module.Finite ℂ (fixedVectors (ρ.comp f) U.toSubgroup) :=
      (isAdmissible_of_equiv e ha).2 U
    have hle : fixedVectors ρ K.toSubgroup ≤ fixedVectors (ρ.comp f) U.toSubgroup := by
      intro v hv
      change ∀ b : U, ρ (f b) v = v
      exact fun b => hv ⟨f b, b.property⟩
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

end ComponentFunctors

namespace ClassicalLevi
variable {G E : Type u} [Group G] [TopologicalSpace G] [Field E] [tE : TopologicalSpace E]
    {P H : Subgroup G} {L : ClassicalLevi E P}

/-- The radical belongs to the identity subgroup and component membership of
Levi elements is read entirely on the residual factor. -/
structure Component (L : ClassicalLevi E P) (H : Subgroup G) where
  radical : L.U ≤ H
  K : Subgroup L.H
  mem : ∀ m : L.M, m.val ∈ H ↔ (L.equiv m).2 ∈ K

namespace Component
variable (C : L.Component H)

/-- Coordinates on the intersection Levi, with unchanged GL factor. -/
def coords : L.M.subgroupOf H ≃ₜ* GeneralLinear L.k E × C.K where
  toFun m := let z := H.subtype.subgroupComap L.M m
             ((L.equiv z).1, ⟨(L.equiv z).2, (C.mem z).mp m.val.property⟩)
  invFun x := let z := L.equiv.symm (x.1,x.2.val)
              ⟨⟨z.val, (C.mem z).mpr (by simp [z, x.2.property])⟩, z.property⟩
  left_inv m := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : L.M => z.val) (L.equiv.symm_apply_apply (H.subtype.subgroupComap L.M m))
  right_inv x := by
    have h := L.equiv.apply_symm_apply (x.1,x.2.val)
    exact Prod.ext (congrArg (fun z : GeneralLinear L.k E × L.H => z.1) h) (Subtype.ext (congrArg (fun z : GeneralLinear L.k E × L.H => z.2) h))
  map_mul' a b := by
    have h := map_mul (L.equiv.toMonoidHom.comp (H.subtype.subgroupComap L.M)) a b
    exact Prod.ext (congrArg (fun z : GeneralLinear L.k E × L.H => z.1) h) (Subtype.ext (congrArg (fun z : GeneralLinear L.k E × L.H => z.2) h))
  continuous_toFun := by
    have h : Continuous (H.subtype.subgroupComap L.M) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (L.equiv.continuous.comp h).fst.prodMk ((L.equiv.continuous.comp h).snd.subtype_mk _)
  continuous_invFun := by
    have h := L.equiv.symm.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_snd (X := GeneralLinear L.k E) (Y := C.K))))
    exact ((continuous_subtype_val.comp h).subtype_mk _).subtype_mk _

/-- Intersection parabolic and connected Levi data. No maximality of the
intersection is required. -/
abbrev inside : ClassicalLevi E (P.subgroupOf H) where
  M := L.M.subgroupOf H
  U := L.U.subgroupOf H
  decomp := (part (D := L.par) C.radical).split
  closed := L.closed.preimage continuous_subtype_val
  k := L.k
  pos := L.pos
  H := C.K
  equiv := C.coords

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
  (ho : IsOpen (H : Set G))

/-- The Jacquet comparison on the common first factor. -/
def firstEquiv (ho : IsOpen (H : Set G)) (π : SmoothRep.{0,u,v} ℂ G) :
    Representation.Equiv
      (((jacquetFunctor C.inside.decomp C.inside.closed).obj
        (SmoothRep.restrictSubgroup H π)).representation.comp (first C.coords))
      (((jacquetFunctor L.decomp L.closed).obj π).representation.comp (first L.equiv)) :=
  compCongr (ComponentFunctors.jacquet (D := L.par) C.radical ho π) (first C.coords)

variable [T2Space G] [TotallyDisconnectedSpace G]

open ComponentFunctors

/-- A prescribed supercuspidal GL factor occurs on either side of the component
comparison exactly when it occurs on the other. The residual factor may change. -/
theorem occurs_iff (ho : IsOpen (H : Set G)) (hM : IsClosed (L.M : Set G))
    (T : LocalFieldData E) (hT : T.topology = tE) (π : SmoothRep.{0,u,v} ℂ G)
    (hl : ((jacquetFunctor C.inside.decomp C.inside.closed).obj
      (SmoothRep.restrictSubgroup H π)).HasFiniteLength)
    (ha : ((jacquetFunctor C.inside.decomp C.inside.closed).obj
      (SmoothRep.restrictSubgroup H π)).IsAdmissible)
    (ρ : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E)) (hi : ρ.IsIrreducible)
    (hc : IsSupercuspidal ρ.representation) :
    (∃ σ, L.Occurs π ρ σ) ↔ ∃ τ, C.inside.Occurs (SmoothRep.restrictSubgroup H π) ρ τ := by
  let W := (jacquetFunctor L.decomp L.closed).obj π
  let Y := (jacquetFunctor C.inside.decomp C.inside.closed).obj (SmoothRep.restrictSubgroup H π)
  have hm : IsClosed (C.inside.M : Set H) := hM.preimage continuous_subtype_val
  let : LocallyCompactSpace L.M := hM.locallyCompactSpace
  let : LocallyCompactSpace C.inside.M := hm.locallyCompactSpace
  constructor
  · rintro ⟨σ, h, hs⟩
    exact recover T hT L.pos C.coords Y hl ha ρ hi hc
      (IsSubquotient.of_equiv_left (C.firstEquiv ho π) (project_first L.equiv W ρ σ h hs))
  · rintro ⟨τ, h, hs⟩
    have hf : Continuous (H.subtype.subgroupComap L.M) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    obtain ⟨hw, hw'⟩ := ascend _ hf W Y (jacquet (D := L.par) C.radical ho π) hl ha
    exact recover T hT L.pos L.equiv W hw hw' ρ hi hc
      (IsSubquotient.of_equiv_left (C.firstEquiv ho π).symm (project_first C.coords Y ρ τ h hs))

/-- Restriction and lifting preserve the same twist and any test on its unitary base. -/
theorem occursTwist_iff (ho : IsOpen (H : Set G)) (hM : IsClosed (L.M : Set G))
    (T : LocalFieldData E) (hT : T.topology = tE) (π : SmoothRep.{0,u,v} ℂ G)
    (hl : ((jacquetFunctor C.inside.decomp C.inside.closed).obj
      (SmoothRep.restrictSubgroup H π)).HasFiniteLength)
    (ha : ((jacquetFunctor C.inside.decomp C.inside.closed).obj
      (SmoothRep.restrictSubgroup H π)).IsAdmissible)
    (A : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E) → Prop) (s : ℝ) :
    L.OccursTwist T π A s ↔ C.inside.OccursTwist T (SmoothRep.restrictSubgroup H π) A s := by
  subst tE
  let := T.topology
  constructor
  · rintro ⟨ρ, ρ₀, σ, hi, hc, hu, hA, ht, h⟩
    obtain ⟨hi', hc'⟩ := detTwist_cuspidal T (ρ := ρ.representation) (ρ₀ := ρ₀.representation) hi hc ht
    obtain ⟨τ, hτ⟩ := (C.occurs_iff ho hM T rfl π hl ha ρ hi' hc').mp ⟨σ, h⟩
    exact ⟨ρ, ρ₀, τ, hi, hc, hu, hA, ht, hτ⟩
  · rintro ⟨ρ, ρ₀, τ, hi, hc, hu, hA, ht, h⟩
    obtain ⟨hi', hc'⟩ := detTwist_cuspidal T (ρ := ρ.representation) (ρ₀ := ρ₀.representation) hi hc ht
    obtain ⟨σ, hσ⟩ := (C.occurs_iff ho hM T rfl π hl ha ρ hi' hc').mpr ⟨τ, h⟩
    exact ⟨ρ, ρ₀, σ, hi, hc, hu, hA, ht, hσ⟩

end Component

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A finite-length ambient representation contributes exactly the twists of
its irreducible subquotients, with no irreducibility assumption on restriction. -/
theorem occursTwist_iff_simple (L : ClassicalLevi E P) (T : LocalFieldData E)
    (π : SmoothRep.{0,u,v} ℂ G) (hl : π.HasFiniteLength)
    (hf : SmoothRep.PreservesFiniteLengthShortExact (jacquetFunctor.{u,v} L.decomp L.closed))
    (hu : Jacquet.Localization.IsLimitOfCompactSubgroups L.U)
    (A : SmoothRep.{0,u,v} ℂ (GeneralLinear L.k E) → Prop) (s : ℝ) :
    L.OccursTwist T π A s ↔ ∃ X : SmoothRep.{0,u,v} ℂ G, X.IsIrreducible ∧
      SmoothRep.IsSubquotient X π ∧ L.OccursTwist T X A s := by
  let J := jacquetFunctor.{u,v} L.decomp L.closed
  constructor
  · rintro ⟨ρ, ρ₀, σ, hi, hc, hρ, hA, ht, hy, hs⟩
    let Y := SmoothRep.of (productAction L.equiv ρ σ) (smooth_subquotient (J.obj π) _ hs)
    have hY : SmoothRep.IsSubquotient Y (J.obj π) := SmoothRep.isSubquotient_iff_representation.mpr hs
    obtain ⟨X, hx, hX, h⟩ := exists_irreducible_of_isSubquotient_map_of_finiteLength hf hl hy hY
    exact ⟨X, hx, hX, ρ, ρ₀, σ, hi, hc, hρ, hA, ht, hy, SmoothRep.isSubquotient_iff_representation.mp h⟩
  · rintro ⟨X, _, hX, ρ, ρ₀, σ, hi, hc, hρ, hA, ht, hy, hs⟩
    have h := ExactSmoothTransport.map_isSubquotient J
      (jacquetFunctor_mapsShortExactIntertwiners L.decomp L.closed hu) hX
    exact ⟨ρ, ρ₀, σ, hi, hc, hρ, hA, ht, hy, (SmoothRep.isSubquotient_iff_representation.mp h).trans hs⟩

end ClassicalLevi
end Langlands.Endoscopy.CoTempered
