import Langlands.AbelianScheme.ChevalleyRankDvrSpecializationProof
import Langlands.AbelianScheme.ChevalleyRankGenericBoundProof
import Langlands.AbelianScheme.ChevalleyRankOpennessReductionProof

/-! # Semicontinuity of the two Chevalley ranks -/

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (pullback)

namespace Langlands.AbelianScheme

namespace ChevalleyLoci

variable {S : Scheme.{u}} {P H : CommGroupScheme S}

/-- The original family and its relative identity component give the same rank loci. -/
theorem component_eq {i : H ⟶ P} (hi : GroupScheme.IsRelativeIdentityComponent P.toGrp
    (CommGroupScheme.groupHom i)) (hs : Smooth P.X.hom) (hH : Smooth H.X.hom)
    (hc : GeometricallyConnected H.X.hom) (p : ℕ → ℕ → Prop) :
    chevalleyRankLocus P p = chevalleyRankLocus H p := by
  ext x
  constructor
  · rintro ⟨k, _, _, s, a, t, hx, h, hp⟩
    have hi' := hi.baseChange s
    obtain ⟨⟨A, q, hq, ha, ht⟩, -⟩ := GeometricChevalley.on_component
      (i := (CommGroupScheme.baseChange s).map i) hi'
      (inferInstanceAs (Smooth (pullback.snd P.X.hom s))) h
    exact ⟨k, inferInstance, inferInstance, s, a, t, hx,
      ⟨(CommGroupScheme.baseChange s).obj H, 𝟙 _,
       GroupScheme.RelativeIdentityComponent.isRelativeIdentityComponent_id hi',
       A, q, ha, hq.2.1, ht, hq.2.2.2⟩, hp⟩
  · rintro ⟨k, _, _, s, a, t, hx, h, hp⟩
    have hi' := hi.baseChange s
    obtain ⟨⟨A, q, hq, ha, ht⟩, -⟩ := GeometricChevalley.on_component
      (i := 𝟙 ((CommGroupScheme.baseChange s).obj H))
      (GroupScheme.RelativeIdentityComponent.isRelativeIdentityComponent_id hi')
      (inferInstanceAs (Smooth (pullback.snd H.X.hom s))) h
    exact ⟨k, inferInstance, inferInstance, s, a, t, hx,
      ⟨(CommGroupScheme.baseChange s).obj H, (CommGroupScheme.baseChange s).map i, hi',
       A, q, ha, hq.2.1, ht, hq.2.2.2⟩, hp⟩

/-- On a neighbourhood of constant total dimension `d`, a lower bound `n` for
the abelian rank amounts to the upper bound `d - n` for the affine rank,
provided `n ≤ d` as ensured by the starting point. -/
theorem abelian_open (hs : Smooth P.X.hom)
    (ht : ∀ m : ℕ, IsOpen (chevalleyRankLocus P fun _ t => t ≤ m)) (n : ℕ) :
    IsOpen (chevalleyRankLocus P fun a _ => n ≤ a) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨k, _, _, s, a, t, hx, h, hn⟩
  obtain ⟨U, d, hU, hsum⟩ := (chevalleyRanksWellDefined S P hs).2.2 x
  have hd := hsum k s a t ⟨x, hx, hU⟩ h
  refine ⟨(U : Set S) ∩ chevalleyRankLocus P (fun _ t => t ≤ d - n), ?_,
    U.isOpen.inter (ht _), hU, k, inferInstance, inferInstance, s, a, t, hx, h, ?_⟩
  · rintro y ⟨hyU, l, _, _, s', b, u, hy, h', hu⟩
    have hd' := hsum l s' b u ⟨y, hy, hyU⟩ h'
    refine ⟨l, inferInstance, inferInstance, s', b, u, hy, h', ?_⟩
    omega
  · omega

theorem of_connected_affine_open
    (ho : ∀ (S : Scheme.{u}) (P : CommGroupScheme S), Smooth P.X.hom →
      GeometricallyConnected P.X.hom → ∀ n : ℕ, IsOpen (chevalleyRankLocus P fun _ t => t ≤ n)) :
    ChevalleyRankSemicontinuityStatement.{u} := by
  intro S P hs
  obtain ⟨hex, hu, -⟩ := chevalleyRanksWellDefined S P hs
  obtain ⟨H, i, hi, hH, hc⟩ := exists_commutative_identityComponent P hs
  have ht : ∀ n : ℕ, IsOpen (chevalleyRankLocus P fun _ t => t ≤ n) := by
    intro n
    rw [component_eq (i := i) hi hs hH hc]
    exact ho S H hH hc n
  exact ⟨hex, hu, abelian_open hs ht, ht⟩

end ChevalleyLoci

theorem chevalleyRankSemicontinuity : ChevalleyRankSemicontinuityStatement.{u} :=
  ChevalleyLoci.of_connected_affine_open
    (chevalleyRankOpennessReduction chevalleyRanksWellDefined
      chevalleyRankDvrSpecialization chevalleyRankGenericBound)

end Langlands.AbelianScheme
