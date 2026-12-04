import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesWeyl
import Langlands.Covering.KazhdanPatterson.TorusPreimageHeisenberg
import Langlands.Covering.KazhdanPatterson.HeisenbergSmoothInduction

/-! # Genuine principal series depend only on the central character -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} {σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

namespace KPPrincipalSeriesCharacter

/-- Two inducing data with the same restriction to the centre of the covered torus give
isomorphic genuine torus representations (Stone–von Neumann). -/
theorem nonempty_torusRepresentation_iso (hn : (n : F) ≠ 0)
    (P Q : KPPrincipalSeriesCharacter σ D ε) (h : P.centralCharacter = Q.centralCharacter) :
    Nonempty (P.torusRepresentation ≅ Q.torusRepresentation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : T2Space σ.Extension := D.t2Space
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := leviPreimage (BlockShape.singletons r) σ
  let : T2Space M := inferInstanceAs (T2Space (leviPreimage (BlockShape.singletons r) σ))
  let : NonarchimedeanGroup M := subgroupNonarchimedean (leviPreimage (BlockShape.singletons r) σ)
  let hN := isHeisenbergType_leviPreimage_singletons σ hn
  let hLagP := isLagrangian_of_isMaximalCommutative σ P.maximal
  let hLagQ := isLagrangian_of_isMaximalCommutative σ Q.maximal
  have hθP := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => P.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
    P.character P.coefficient (hN.le_of_isLagrangian hLagP)
  have hθQ := injective_comp_inclusion_range_leviCoefficientInclusion σ ε
    (fun a => Q.maximal.center_le (leviPreimageCoefficientInclusion_mem_center _ σ a))
    Q.character Q.coefficient (hN.le_of_isLagrangian hLagQ)
  have hirrP : P.torusRepresentation.obj.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN hLagP P.character hθP P.continuous_character
  have hirrQ : Q.torusRepresentation.obj.representation.IsIrreducible :=
    isIrreducible_smoothInduced_lagrangian hN hLagQ Q.character hθQ Q.continuous_character
  have hrank : Module.rank ℂ (Representation.IntertwiningMap
      P.torusRepresentation.obj.representation Q.torusRepresentation.obj.representation) = 1 :=
    rank_intertwiningMap_smoothInduced hN hLagQ Q.character hθQ Q.continuous_character
      P.torusRepresentation.obj.representation hirrP fun z hz v => by
        have h1 := smoothInduced_lagrangian_apply_of_mem_center hLagP P.character hz v
        refine h1.trans ?_
        have h2 := DFunLike.congr_fun h ⟨z, hz⟩
        change P.character ⟨z, _⟩ = Q.character ⟨z, _⟩ at h2
        rw [h2]
        rfl
  have : Nontrivial (Representation.IntertwiningMap
      P.torusRepresentation.obj.representation Q.torusRepresentation.obj.representation) :=
    rank_pos_iff_nontrivial.mp (by rw [hrank]; exact one_pos)
  obtain ⟨η, hη⟩ := exists_ne (0 : Representation.IntertwiningMap
    P.torusRepresentation.obj.representation Q.torusRepresentation.obj.representation)
  have hb : Function.Bijective η :=
    (Representation.IsIrreducible.bijective_or_eq_zero η).resolve_right hη
  exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso (η.ofBijective hb))⟩

/-- Two inducing data with the same restriction to the centre of the covered torus give
isomorphic genuine principal series. -/
theorem nonempty_principalSeries_iso (hn : (n : F) ≠ 0)
    (P Q : KPPrincipalSeriesCharacter σ D ε) (h : P.centralCharacter = Q.centralCharacter) :
    Nonempty ((P.principalSeries hn).obj ≅ (Q.principalSeries hn).obj) := by
  obtain ⟨e⟩ := nonempty_torusRepresentation_iso hn P Q h
  exact ⟨(ObjectProperty.ι _).mapIso
    ((kpNormalizedInduction.{u, u} σ D hn ε (BlockShape.singletons r)).mapIso e)⟩

end KPPrincipalSeriesCharacter

end Langlands.KazhdanPatterson
