import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist

/-! # Comparisons for real determinant twists of genuine representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open ClosedSemidirect (trivialRadicalCharacter)
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uA uF uG uV

section RealPowers

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A] {G : Type uG} [Group G]
  [TopologicalSpace G] {r : ℕ} (ι : A →* G) (p : G →* GeneralLinear r F)
  (hp : Continuous p) (hpι : ∀ a, p (ι a) = 1) (ε : FaithfulCoefficientCharacter A)

local notation "Twist" => kpRealPowerTwist ι p hp hpι ε
local notation "Norm" => MonoidHom.comp (JacquetLanglands.determinantNorm F r) p

/-- Real power zero of the determinant norm acts by the trivial twist. -/
def kpRealPowerTwistZeroIso (π : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    (Twist 0).obj π ≅ π :=
  ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq
    (realPowerTwist_zero Norm π.obj.representation)))

/-- Twisting by the negative exponent cancels the real determinant twist. -/
def kpRealPowerTwistNegCancelIso (s : ℝ) (π : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    (Twist (-s)).obj ((Twist s).obj π) ≅ π :=
  ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq
    (realPowerTwist_neg_cancel Norm s π.obj.representation)))

theorem kpRealPowerTwist_isIrreducible_iff (s : ℝ) (π : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    ((Twist s).obj π).obj.IsIrreducible ↔ π.obj.IsIrreducible :=
  SmoothRep.isIrreducible_twist_iff (kpRealPowerCharacter p s)
    (isOpen_ker_kpRealPowerCharacter p hp s) π.obj

end RealPowers

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Pullbacks of real determinant powers are trivial on the lifted unipotent radical. -/
theorem kpRealPowerCharacter_eq_one_of_mem_kpRadical
    (B : BlockShape r) (s : ℝ) {x : σ.Extension}
    (hx : letI : TopologicalSpace σ.Extension := D.topology; x ∈ (kpParabolicTriple σ D hn B).U) :
    kpRealPowerCharacter (projection σ) s x = 1 := by
  apply Units.ext
  rw [coe_kpRealPowerCharacter, det_projection_eq_one_of_mem_kpRadical σ D hn B hx]
  simp

/-- A real determinant twist fixes the restricted action on each lifted radical, so
quasicuspidality is unchanged. -/
theorem isKPQuasicuspidal_realPowerTwist_iff {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (s : ℝ) (ρ : Representation ℂ σ.Extension V) :
    IsKPQuasicuspidal σ D hn (Langlands.twist (kpRealPowerCharacter (projection σ) s) ρ) ↔
      IsKPQuasicuspidal σ D hn ρ := by
  let : TopologicalSpace σ.Extension := D.topology
  apply forall_congr'
  intro B
  apply imp_congr_right
  intro _
  let U := (kpParabolicTriple σ D hn B).U
  let χ := kpRealPowerCharacter (projection σ) s
  have hr : (Langlands.twist χ ρ).comp U.subtype = ρ.comp U.subtype := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro v
    change (χ x.val : ℂ) • ρ x.val v = ρ x.val v
    rw [kpRealPowerCharacter_eq_one_of_mem_kpRadical σ D hn B s x.property, Units.val_one, one_smul]
  change Subsingleton (Representation.Coinvariants ((Langlands.twist χ ρ).comp U.subtype)) ↔
    Subsingleton (Representation.Coinvariants (ρ.comp U.subtype))
  rw [hr]

variable (B : BlockShape r) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option maxHeartbeats 1500000 in
/-- A common real determinant twist of the inducing blocks preserves irreducibility of the
normalized induction from the covered Levi. -/
theorem kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff
    (s : ℝ) (V : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B) :
    letI : TopologicalSpace σ.Extension := D.topology
    ((kpNormalizedInduction σ D hn ε B).obj
      ((coveredLeviBlockRealPowerTwist B σ D ε (fun _ => s)).obj V)).obj.IsIrreducible ↔
      ((kpNormalizedInduction σ D hn ε B).obj V).obj.IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  let θ := trivialRadicalCharacter T
  let χ : Induction.SmoothCharacter ℂ σ.Extension := ⟨kpRealPowerCharacter (projection σ) s,
    isOpen_ker_kpRealPowerCharacter (projection σ) D.continuous_projection s⟩
  let W := (coveredLeviBlockRealPowerTwist B σ D ε (fun _ => s)).obj V
  let Vχ := V.obj.twist (χ.toMonoidHom.comp T.M.subtype)
    (χ.isOpen_ker.preimage continuous_subtype_val)
  have hW : W.obj.representation = Vχ.representation :=
    congrArg (fun η => Langlands.twist η V.obj.representation)
      (coveredLeviBlockRealPowerCharacter_const B σ s)
  let j : W.obj ≅ Vχ := SmoothRep.mkIso (equivOfRepresentationEq hW)
  have hχU (u : σ.Extension) (hu : u ∈ T.U) : χ.toMonoidHom u = 1 :=
    kpRealPowerCharacter_eq_one_of_mem_kpRadical σ D hn B s hu
  let iso := θ.normalizedInductionTwistIso χ hχU V.obj ≪≫
    (θ.normalizedInductionFunctor.mapIso j).symm
  change (θ.normalizedInductionFunctor.obj W.obj).IsIrreducible ↔
    (θ.normalizedInductionFunctor.obj V.obj).IsIrreducible
  exact ⟨fun h => (SmoothRep.isIrreducible_twist_iff _ _ _).mp
      (SmoothRep.isIrreducible_of_iso iso.symm h),
    fun h => SmoothRep.isIrreducible_of_iso iso ((SmoothRep.isIrreducible_twist_iff _ _ _).mpr h)⟩

end Langlands.KazhdanPatterson
