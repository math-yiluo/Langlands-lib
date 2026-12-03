import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductRealTwist
import Langlands.Covering.KazhdanPatterson.ParabolicInductionTwist
import Langlands.Representation.Jacquet.CharacterTwistEquiv
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons

/-! # Common real determinant shifts of covered cuspidal products -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open ClosedSemidirect (trivialRadicalCharacter)
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

universe uF uA uG uV

attribute [local instance] trivialCoefficientAction

section RealCharacters

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type uA} [CommGroup A]
  {G : Type uG} [Group G] {r : ℕ}
  (ι : A →* G) (p : G →* GeneralLinear r F)

@[simp]
theorem kpRealPowerCharacter_zero : kpRealPowerCharacter p 0 = 1 := by
  simp [kpRealPowerCharacter]

theorem kpRealPowerCharacter_add (s t : ℝ) :
    kpRealPowerCharacter p (s + t) = kpRealPowerCharacter p s * kpRealPowerCharacter p t := by
  ext g
  simp [kpRealPowerCharacter, realPowerCharacter_add]

variable [TopologicalSpace G]
  (hp : Continuous p) (hpι : ∀ a, p (ι a) = 1) (ε : FaithfulCoefficientCharacter A)

/-- Successive real determinant shifts add their exponents. -/
def kpRealPowerTwistAddIso (s t : ℝ) (π : GenuineSmoothRep.{uA, uG, uV} ι ε) :
    (kpRealPowerTwist ι p hp hpι ε s).obj ((kpRealPowerTwist ι p hp hpι ε t).obj π) ≅
      (kpRealPowerTwist ι p hp hpι ε (s + t)).obj π :=
  ObjectProperty.isoMk _ (SmoothRep.mkIso (equivOfRepresentationEq (by
    change Langlands.twist (kpRealPowerCharacter p s)
        (Langlands.twist (kpRealPowerCharacter p t) π.obj.representation) =
      Langlands.twist (kpRealPowerCharacter p (s + t)) π.obj.representation
    rw [kpRealPowerCharacter_add, twist_twist])))

end RealCharacters

section Cover

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- Shifting every covered Levi block by the same real determinant exponent
is the ambient determinant shift of its normalized induction. -/
def kpNormalizedInductionConstRealPowerTwistIso (s : ℝ)
    (τ : KPGenuineLeviSmoothRep.{uV, uF} σ D.topology ε B) :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpRealPowerTwist (inl σ) (projection σ) D.continuous_projection (projection_inl σ) ε s).obj
        ((kpNormalizedInduction σ D hn ε B).obj τ) ≅
      (kpNormalizedInduction σ D hn ε B).obj
        ((coveredLeviBlockRealPowerTwist B σ D ε (fun _ => s)).obj τ) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  let θ := trivialRadicalCharacter T
  let χ : Induction.SmoothCharacter ℂ σ.Extension :=
    ⟨kpRealPowerCharacter (projection σ) s,
      isOpen_ker_kpRealPowerCharacter (projection σ) D.continuous_projection s⟩
  let W := τ.obj.twist (χ.toMonoidHom.comp T.M.subtype)
    (χ.isOpen_ker.preimage continuous_subtype_val)
  have hW : W.representation =
      ((coveredLeviBlockRealPowerTwist B σ D ε (fun _ => s)).obj τ).obj.representation := by
    change Langlands.twist ((kpRealPowerCharacter (projection σ) s).comp
        (leviPreimage B σ).subtype) τ.obj.representation =
      Langlands.twist (coveredLeviBlockRealPowerCharacter B σ (fun _ => s)) τ.obj.representation
    rw [coveredLeviBlockRealPowerCharacter_const]
  exact ObjectProperty.isoMk _ ((θ.normalizedInductionTwistIso χ
      (fun x hx => kpRealPowerCharacter_eq_one_of_mem_kpRadical σ D hn B s hx) τ.obj) ≪≫
    θ.normalizedInductionFunctor.mapIso (SmoothRep.mkIso (equivOfRepresentationEq hW)))

end Cover

end Langlands.KazhdanPatterson
