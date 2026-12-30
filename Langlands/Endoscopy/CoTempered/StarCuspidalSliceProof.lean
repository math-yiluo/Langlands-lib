import Langlands.Endoscopy.CoTempered.StarCuspidalSlice
import Langlands.Representation.Compact.CharZeroAverage
import Langlands.Topology.LocallyProfiniteProof

/-! # A supercuspidal quotient via a compact open slice -/

namespace Langlands.Endoscopy.CoTempered
open WeylBranchPieces GeneralLinear TwoFactorExistence Compact.CharZero
universe u g r

namespace StarCuspidalSlice
variable {A : Type u} [Group A] [TopologicalSpace A]
    {H : Type g} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    {V X : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (W : Representation ℂ (A × H) V)

/-- Lift one nonzero vector and shrink its stabilizer in the second group. -/
theorem compact_slice (hW : IsSmooth W) (ρ : Representation ℂ A X) (hi : ρ.IsIrreducible)
    (hs : IsSubquotient (first W) ρ) :
    ∃ K : OpenSubgroup H, IsCompact (K : Set H) ∧
      IsSubquotient (secondFixed W K.toSubgroup).toRepresentation ρ := by
  obtain ⟨S, q, hq⟩ := hs
  have : IsSimpleModule (MonoidAlgebra ℂ A) ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hi
  have : Nontrivial X := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) ρ.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  obtain ⟨v, hv⟩ := hq x
  obtain ⟨O, hO⟩ := hW v.1
  let L := O.comap (MonoidHom.inr A H) (continuous_const.prodMk continuous_id)
  obtain ⟨K, hK, hKL⟩ := ((Topology.LocallyProfiniteProof.vanDantzig H).mp
    Topology.isLocallyProfinite_of_mathlib).2 _ L.mem_nhds_one
  let B := secondFixed W K.toSubgroup
  have hfix : v.1 ∈ B.toSubmodule := fun k => hO ⟨_, hKL k.2⟩
  let R : Subrepresentation B.toRepresentation :=
    { toSubmodule := S.toSubmodule.comap B.toSubmodule.subtype
      apply_mem_toSubmodule := fun a _ h => S.apply_mem_toSubmodule a h }
  let j : R.toSubmodule →ₗ[ℂ] S.toSubmodule :=
    LinearMap.codRestrict S.toSubmodule (B.toSubmodule.subtype ∘ₗ R.toSubmodule.subtype)
      (fun v => v.2)
  let p : R.toRepresentation.IntertwiningMap ρ :=
    { toLinearMap := q.toLinearMap ∘ₗ j
      isIntertwining' := fun a => by
        ext w
        exact LinearMap.congr_fun (q.isIntertwining' a) (j w) }
  refine ⟨K, hK, R, p, (Representation.IsIrreducible.surjective_or_eq_zero p).resolve_right ?_⟩
  intro h
  apply hx
  rw [← hv]
  exact LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h)
    (⟨⟨v.1, hfix⟩, v.2⟩ : R.toSubmodule)

omit [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] in
/-- The second-factor average is a first-factor intertwiner onto the slice. -/
theorem projection (hW : IsSmooth W) (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) :
    ∃ f : (first W).IntertwiningMap (secondFixed W K.toSubgroup).toRepresentation,
      Function.Surjective f := by
  have h : IsSmooth (second W) := by
    intro v
    obtain ⟨O, hO⟩ := hW v
    exact ⟨O.comap (MonoidHom.inr A H) (continuous_const.prodMk continuous_id),
      fun k => hO ⟨_, k.2⟩⟩
  refine ⟨{ toLinearMap := fixedProjection _ h K hK, isIntertwining' := ?_ }, ?_⟩
  · intro a
    let t : (second W).IntertwiningMap (second W) :=
      { toLinearMap := first W a
        isIntertwining' := fun b => LinearMap.ext (first_second_comm W a b) }
    exact LinearMap.ext fun v => Subtype.ext
      (LinearMap.congr_fun (averageMap_commute _ _ h h K hK t) v).symm
  · intro v
    exact ⟨v.val, fixedProjection_fixed _ h K hK v⟩

/-- Apply the quotient half of the cuspidal constituent theorem on the one-block Levi. -/
theorem quotient {E : Type u} [Field E] (T : LocalFieldData E) {n : ℕ} (hn : 0 < n)
    (Y : Representation ℂ (GeneralLinear n E) V) (ρ : Representation ℂ (GeneralLinear n E) X) :
    letI := T.topology
    IsAdmissible Y → ρ.IsIrreducible → IsSupercuspidal ρ → IsSubquotient Y ρ →
      ∃ f : Y.IntertwiningMap ρ, Function.Surjective f := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let B := CuspidalSupport.LeviAdmissibility.oneBlock n hn
  let e := B.singleBlockLeviEquivContinuous rfl E
  intro hY hi hc hs
  let C := SmoothRep.pullback e (SmoothRep.of Y hY.1)
  let D := SmoothRep.pullback e (SmoothRep.of ρ hc.1.1)
  have hC : C.IsAdmissible := isAdmissible_comp_continuousMulEquiv Y e hY
  have hD : D.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff ρ e).mpr hi
  have hDc : CuspidalSupport.IsLeviCuspidal B D.representation :=
    (AllField.CuspidalSupport.singleBlockCuspidalityClause T n B rfl X ρ).mpr hc
  have hsub : SmoothRep.IsSubquotient D C :=
    SmoothRep.isSubquotient_iff_representation.mpr (hs.comp e.toMonoidHom)
  obtain ⟨q, hq⟩ := (AllFieldBZ.CuspidalSupport.leviCuspidalConstituentTheorem
    (AllFieldBZ.LocalFieldPackage.ofField E) T B C D hC hD hDc hsub).2
  refine ⟨{ toLinearMap := (SmoothRep.hom q).toLinearMap, isIntertwining' := ?_ }, hq⟩
  intro g
  obtain ⟨g, rfl⟩ := e.surjective g
  exact (SmoothRep.hom q).isIntertwining' g

end StarCuspidalSlice

theorem starCuspidalSlice : StarCuspidalSliceStatement.{u,g,r} := by
  intro E _ T n hn H _ _ _ _ _ _ V X _ _ _ _ W ρ
  let := T.topology
  intro hW hi hc hs
  obtain ⟨K, hK, hocc⟩ := StarCuspidalSlice.compact_slice W hW.1 ρ hi hs
  obtain ⟨q, hq⟩ := StarCuspidalSlice.quotient T hn _ ρ
    (isAdmissible_of_le_secondFixed hW K _ le_rfl) hi hc hocc
  obtain ⟨p, hp⟩ := StarCuspidalSlice.projection W hW.1 K hK
  exact ⟨q.comp p, hq.comp hp⟩

end Langlands.Endoscopy.CoTempered
