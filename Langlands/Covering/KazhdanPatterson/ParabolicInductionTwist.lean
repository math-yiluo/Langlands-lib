import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors
import Langlands.Group.GL.BlockDeterminant
import Langlands.Representation.Category.Twist
import Langlands.Representation.Induction.CharacterTwistProof
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Character twists of normalized induction from a covered Levi -/

noncomputable section

namespace Langlands.ClosedSemidirect.Character

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  {T : Triple G} (θ : Character T) (χ : Induction.SmoothCharacter ℂ G)
  (hχ : ∀ u ∈ T.U, χ.toMonoidHom u = 1)

/-- Multiplication of induced functions by an ambient character exchanges an ambient twist
with its restriction to the Levi when the character is trivial on the radical. -/
def normalizedInductionTwistIso (V : SmoothRep.{0, uG, uV} ℂ T.M) :
    ((θ.normalizedInductionFunctor.obj V).twist χ.toMonoidHom χ.isOpen_ker) ≅
      θ.normalizedInductionFunctor.obj (V.twist (χ.toMonoidHom.comp T.M.subtype)
        (χ.isOpen_ker.preimage continuous_subtype_val)) := by
  let Vχ := V.twist (χ.toMonoidHom.comp T.M.subtype) (χ.isOpen_ker.preimage continuous_subtype_val)
  have hcov : Langlands.twist (χ.toMonoidHom.comp T.P.subtype) (θ.inducingRepresentation V.representation) =
      θ.inducingRepresentation Vχ.representation := by
    apply MonoidHom.ext
    intro p
    apply LinearMap.ext
    intro v
    obtain ⟨⟨u, m⟩, rfl⟩ := T.combine_bijective.surjective p
    change (χ.toMonoidHom ((T.combine u m : T.P) : G) : ℂ) •
      θ.inducingRepresentation V.representation (T.combine u m) v = _
    rw [θ.inducingRepresentation_combine, θ.inducingRepresentation_combine,
      T.combine_val, map_mul, hχ u u.property, one_mul]
    exact smul_comm _ _ _
  exact SmoothRep.mkIso ((Induction.smoothInductionTwistEquiv T.P χ
    (θ.inducingRepresentation V.representation)).trans
    (Induction.smoothInducedEquiv T.P (equivOfRepresentationEq hcov)))

end Langlands.ClosedSemidirect.Character

namespace Langlands.KazhdanPatterson

open ClosedSemidirect (trivialRadicalCharacter)
open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (B : BlockShape r)

/-- The canonical lifted unipotent radical has determinant one downstairs. -/
theorem det_projection_eq_one_of_mem_kpRadical {x : σ.Extension}
    (hx : letI : TopologicalSpace σ.Extension := D.topology
      x ∈ (kpParabolicTriple σ D hn B).U) : determinant (projection σ x) = 1 := by
  let s := (blockUnipotentSplitting B n hn (projection σ) (projection_surjective σ)
    σ.ker_projection_le_center (σ.ker_projection_pow n (fun a => Subtype.ext a.property))).default
  change x ∈ s.val.range at hx
  obtain ⟨u, rfl⟩ := hx
  rw [s.property u]
  obtain ⟨p, hp, hu⟩ := u.property
  change B.leviProjection F p = 1 at hp
  rw [← hu]
  change determinant p.val = 1
  rw [GeneralLinear.determinant_blockParabolic B p, hp]
  simp

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A smooth ambient twist trivial on the full determinant-power subgroup gives the same
irreducibility criterion for normalized induction of the twisted Levi action. -/
theorem kpNormalizedInduction_isIrreducible_of_twist_iff
    (χ : letI : TopologicalSpace σ.Extension := D.topology; Induction.SmoothCharacter ℂ σ.Extension)
    (hχ : letI : TopologicalSpace σ.Extension := D.topology
      ∀ x ∈ determinantPowerPreimage σ n, χ.toMonoidHom x = 1)
    (V W : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B)
    (hW : letI : TopologicalSpace σ.Extension := D.topology
      W.obj = V.obj.twist (χ.toMonoidHom.comp (leviPreimage B σ).subtype)
        (χ.isOpen_ker.preimage continuous_subtype_val)) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpNormalizedInduction σ D hn ε B).obj W).obj.IsIrreducible ↔
      ((kpNormalizedInduction σ D hn ε B).obj V).obj.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  have hχU (u : σ.Extension) (hu : u ∈ T.U) : χ.toMonoidHom u = 1 := by
    apply hχ
    change determinant (projection σ u) ∈ (powMonoidHom (α := Fˣ) n).range
    rw [det_projection_eq_one_of_mem_kpRadical σ D hn B hu]
    exact Subgroup.one_mem _
  let θ := trivialRadicalCharacter T
  have iso := θ.normalizedInductionTwistIso χ hχU V.obj
  change (θ.normalizedInductionFunctor.obj W.obj).IsIrreducible ↔
    (θ.normalizedInductionFunctor.obj V.obj).IsIrreducible
  rw [hW]
  exact ⟨fun h => (SmoothRep.isIrreducible_twist_iff _ _ _).mp
      (SmoothRep.isIrreducible_of_iso iso.symm h),
    fun h => SmoothRep.isIrreducible_of_iso iso ((SmoothRep.isIrreducible_twist_iff _ _ _).mpr h)⟩

end Langlands.KazhdanPatterson
