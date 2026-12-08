import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanProof
import Langlands.GroupScheme.IntegralModel.OfReductive
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Reductive.TorusFibreMaximality
import Langlands.GroupScheme.Torus.FieldPointMaximality
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.SubgroupBaseChange

/-! # The Cartan decomposition for a group defined over a subfield of the integers -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {L F : Type u} [Field L] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra L 𝒪[F]]
  {G : GroupScheme (Spec (CommRingCat.of L))} {T : CommGroupScheme (Spec (CommRingCat.of L))}
  {i : T.toGrp ⟶ G}

local notation "a" => Spec.algebraMap L 𝒪[F]
local notation "e" => Spec.algebraMap 𝒪[F] F

/-- Let `G` be a connected reductive group over a field `L`, `i : T → G` a split
maximal torus, and `F` a nonarchimedean local field whose ring of integers is an
`L`-algebra. Every point of `G(F)` is `y₁ · i(s) · y₂` with `y₁, y₂ ∈ G(𝒪[F])`
and `s ∈ T(F)`. -/
theorem exists_cartan_baseChange (hG : IsConnectedReductive G) (hT : IsSplitTorus T.toGrp)
    (hi : IsMaximalTorus i)
    (g : rationalPoints ((baseChange e).obj ((baseChange a).obj G))) :
    ∃ y₁ y₂ : rationalPoints ((baseChange a).obj G),
      ∃ s : rationalPoints
          ((CommGroupScheme.baseChange e).obj ((CommGroupScheme.baseChange a).obj T)).toGrp,
        g = baseChangeSectionHom e _ y₁ *
            rationalPoints.map ((baseChange e).map ((baseChange a).map i)) s *
          baseChangeSectionHom e _ y₂ := by
  have hred : IsReductive ((baseChange a).obj G) := hG.isReductive.baseChange a
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth ((baseChange a).obj G).X.hom := hred.smooth
  have : IsAffineHom ((baseChange a).obj G).X.hom := hred.isAffineHom
  let M := IntegralModel.ofReductive (K := F) ((baseChange a).obj G) hred
  let S := (CommGroupScheme.baseChange a).obj T
  let j : S.toGrp ⟶ M.group := (baseChange a).map i
  have hfib : IsFibrewiseMaximalTorus i := hi.isFibrewiseMaximalTorus
  have hS : IsSplitTorus S.toGrp := hT.baseChange a
  have hspecial : IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
      ((baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) :=
    (isMaximalTorus_baseChange_comp a (Spec.algebraMap ↥𝒪[F] 𝓀[F]) T i
      (hfib.fieldPoint _)).isMaximalSplitTorus (hS.baseChange _)
  have hgen : M.genericTorusMap S j = (baseChange e).map j :=
    Category.comp_id ((baseChange e).map j)
  have hgeneric : IsMaximalSplitTorus (M.genericTorusMap S j) := by
    rw [hgen]
    exact (isMaximalTorus_baseChange_comp a e T i (hfib.fieldPoint _)).isMaximalSplitTorus
      (hS.baseChange e)
  obtain ⟨k₁, ⟨y₁, rfl⟩, k₂, ⟨y₂, rfl⟩, s, hs⟩ :=
    BruhatTits.Cartan.hyperspecialModelTorusCartan F _ (hred.isConnectedReductive_algebraMap F)
      M (hred.isConnectedReductive_algebraMap 𝓀[F]) S hS j (IsClosedSubgroup.baseChange a hi.2.1) hspecial hgeneric g
  refine ⟨y₁, y₂, s, ?_⟩
  rw [hs, IntegralModel.ofReductive_integralPointMap, IntegralModel.ofReductive_integralPointMap,
    hgen]
  rfl

end Langlands.GroupScheme
